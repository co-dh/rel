module


public import Rel.Run.Asc



public import Rel.Run.Lang.Schema


-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The elaborator of the Rel language (`doc/finished/rel-lang-design.md` §a, §e): names resolved, every term typed
    `A ⟶ B` over the declared objects, definitions expanded, a body whose declared parameter is given a family
    lifted by the rows of §e. Two passes: `elabE` types the surface term into `Pre` with object variables,
    unified as it goes; `build` reads the solved objects and gives `Tm`, the core term, indexed by its source,
    target and whether it runs on demand, so its expansion (`Expand`) has no error path. -/

namespace Rel.Lang

open Tab Rel.Alg
open Rel.Kernel (need needSize)

/-! ### Objects as the program names them -/

/-- The declared object `n` as Lean's unifier sees it: one constant per name, so `isDefEq` tells `X` from `N` though
    both are stored as `.long` (F6); irreducible, so the unifier never reads a name as its storage. -/
@[irreducible] def _root_.Rel.Obj.named (_ : String) : Obj := .long

/-- An object up to its declared names: `X` and `N` are both `long` and still different objects. `[A]` is
    `arr`. `mv` is an object variable of the inference, a Lean metavariable of type `Obj`. -/
inductive OTy
  | base (n : String)
  | prod (a b : OTy)
  | sum (a b : OTy)
  | arr (a : OTy)
  /-- `P(A)`, the finite power object `Obj.set` (`doc/set-type.zh.typ`). -/
  | set (a : OTy)
  | mv (m : Lean.MVarId)
  /-- `fix F`, the same functor `Obj.fix` holds (a `PF OTy true`). -/
  | fix (F : PF OTy true)
  deriving Inhabited

-- `deriving BEq` refuses the nested, indexed `PF OTy`, so `PF.beq` is given this comparison as its instance
partial def OTy.beq : OTy → OTy → Bool
  | .base a, .base b => a == b
  | .prod a b, .prod c d | .sum a b, .sum c d => a.beq c && b.beq d
  | .arr a, .arr b | .set a, .set b => a.beq b
  | .mv a, .mv b => a == b
  | .fix F, .fix G => @PF.beq OTy ⟨OTy.beq⟩ _ _ F G
  | _, _ => false

instance : BEq OTy := ⟨OTy.beq⟩

/-- `PF.map`'s terms over the elaborator's: a `Pre` carries its objects as arguments, so `T` ignores them. The unit
    object is never read (`hyloPF` reads a constant place as `const`), so its name is a placeholder. -/
instance : PF.Ob OTy := ⟨.base "1", .prod, .sum⟩

def boolExpr (b : Bool) : Lean.Expr := .const (if b then ``Bool.true else ``Bool.false) []

mutual
/-- `o` as an `Obj` term: a declared object its constant `Obj.named`, a variable its metavariable. -/
def OTy.toExpr : OTy → Lean.Expr
  | .base n => .app (.const ``Obj.named []) (Lean.mkStrLit n)
  | .prod a b => Lean.mkApp2 (.const ``Obj.prod []) a.toExpr b.toExpr
  | .sum a b => Lean.mkApp2 (.const ``Obj.sum []) a.toExpr b.toExpr
  | .arr a => .app (.const ``Obj.arr []) a.toExpr
  | .set a => .app (.const ``Obj.set []) a.toExpr
  | .mv m => .mvar m
  | .fix F => .app (.const ``Obj.fix []) F.toExpr
/-- `F` as a `PF Obj` term, its constants' objects the `OTy.toExpr` of theirs; the proof field is `Eq.refl`, which
    the unifier never reads (proof irrelevance) and the kernel accepts as `a || b` reduces on literals. -/
def PF.toExpr : {c : Bool} → PF OTy c → Lean.Expr
  | _, .one => .app (.const ``Lang.PF.one []) (.const ``Obj [])
  | _, .const A => Lean.mkApp2 (.const ``Lang.PF.const []) (.const ``Obj []) A.toExpr
  | _, .X i => Lean.mkApp2 (.const ``Lang.PF.X []) (.const ``Obj []) (Lean.toExpr i)
  | c, .sum (a := a) (b := b) f g _ => Lean.mkAppN (.const ``Lang.PF.sum []) #[.const ``Obj [], boolExpr a, boolExpr b,
      boolExpr c, f.toExpr, g.toExpr, Lean.mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (boolExpr c)]
  | c, .prod (a := a) (b := b) f g _ => Lean.mkAppN (.const ``Lang.PF.prod []) #[.const ``Obj [], boolExpr a, boolExpr b,
      boolExpr c, f.toExpr, g.toExpr, Lean.mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (boolExpr c)]
end

mutual
/-- An `Obj` term read back: the unifier only assigns `toExpr`'s forms to the variables, so no other form occurs;
    one would print as itself. -/
partial def OTy.ofExpr : Lean.Expr → OTy
  | .app (.const ``Obj.named _) (.lit (.strVal n)) => .base n
  | .app (.app (.const ``Obj.prod _) a) b => .prod (OTy.ofExpr a) (OTy.ofExpr b)
  | .app (.app (.const ``Obj.sum _) a) b => .sum (OTy.ofExpr a) (OTy.ofExpr b)
  | .app (.const ``Obj.arr _) a => .arr (OTy.ofExpr a)
  | .app (.const ``Obj.set _) a => .set (OTy.ofExpr a)
  | .mvar m => .mv m
  | e@(.app (.const ``Obj.fix _) F) => match PF.ofExpr F with | some ⟨true, G⟩ => .fix G | _ => .base s!"{e}"
  | e => .base s!"{e}"
/-- `F` read back with its index; none for a form `PF.toExpr` does not write. -/
partial def PF.ofExpr (e : Lean.Expr) : Option ((b : Bool) × PF OTy b) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Lang.PF.one _, #[_] => some ⟨true, .one⟩
  | .const ``Lang.PF.const _, #[_, A] => some ⟨true, .const (OTy.ofExpr A)⟩
  | .const ``Lang.PF.X _, #[_, i] => do let k ← i.nat?; some ⟨false, .X k⟩
  | .const ``Lang.PF.sum _, #[_, _, _, _, f, g, _] => do
    let ⟨a, f⟩ ← PF.ofExpr f; let ⟨b, g⟩ ← PF.ofExpr g; some ⟨a || b, .sum f g rfl⟩
  | .const ``Lang.PF.prod _, #[_, _, _, _, f, g, _] => do
    let ⟨a, f⟩ ← PF.ofExpr f; let ⟨b, g⟩ ← PF.ofExpr g; some ⟨a && b, .prod f g rfl⟩
  | _, _ => none
end

/-- The object `n` as a program writes it: another program's object, named by its constant
    (`Rel.Prelude.prelude.«1»`), by that constant's last component (`1`), read by Lean's name-literal parser; a name
    that is no constant as it is. -/
def nameShown (n : String) : String :=
  match Lean.Syntax.decodeNameLit ("`" ++ n) with | some (.str _ s) => s | _ => n

/-- `o` as the program writes it (printing only: a base object by `nameShown`). -/
def OTy.exp : OTy → OExp
  | .base n => .name {} (nameShown n)
  | .prod a b => .prod a.exp b.exp
  | .sum a b => .sum a.exp b.exp
  -- `[A]` is an array; printed as the array the interpreter holds
  | .arr a => .list a.exp
  | .set a => .set a.exp
  -- an unknown prints as `?`, never its metavariable's id, which shifts with every elaboration before it
  | .mv _ => .var {} "?"
  -- no surface syntax for `μ(F)` until FIXF-8 (`μ( )`), as in `oexpOf`
  | .fix _ => .name {} "μ"

instance : ToString OTy := ⟨(·.exp.show)⟩

/-! ### An element of an atom: how a literal word is stored and printed back -/

/-- How an element of the atom `t` is written: `(width, float, signed)`, `t`'s layout in the kernels' own table
    (`Kernel.ascLayout`); none where no literal column is built (`Arr.ofFn` takes no `u1`, whose elements are bits,
    and `sym`, `general` have no width). `obj F : t` declares an object at such a `t` only. -/
def litLayout (t : Rel.QAtomicType) : Option (Nat × Bool × Bool) := if t == .u1 then none else Kernel.ascLayout t

/-- The atom `t` by its name (`atomNames`). -/
def atomName (t : Rel.QAtomicType) : String :=
  match atomNames.find? (·.2 == t) with | some (n, _) => n.toString | none => s!"{repr t}"

/-- The atom named `n` (`atomNames`) an object `obj F : t` is declared at: an error where it is none, or one whose
    literal column is not built (`litLayout`), naming the atoms that are. `Embed.stmt` and `#rel_compile` read it. -/
def numAtom (n : Lean.Name) : Except String Rel.QAtomicType :=
  let ok := (atomNames.filter fun (_, t) => (litLayout t).isSome).map (·.1)
  match atomNames.lookup n with
  | some t => if (litLayout t).isSome then pure t else
      throw s!"an object of {atomName t} is not declared: no literal of {atomName t} is stored; the atoms are {ok}"
  | none => throw s!"unknown atom '{n}'; the atoms are {ok}"

/-- `A` as a program writes it, each atom `t` the object named by it (`atomName`), and the atoms it names: where
    `schema S from` puts a column. -/
def oexpOf : Obj → OExp × List Rel.QAtomicType
  | .atom t => (.name {} (atomName t), [t])
  | .prod a b => let (x, s) := oexpOf a; let (y, u) := oexpOf b; (.prod x y, s ++ u)
  | .sum a b => let (x, s) := oexpOf a; let (y, u) := oexpOf b; (.sum x y, s ++ u)
  | .arr a => let (x, s) := oexpOf a; (.list x, s)
  | .one => (.name {} "1", [])
  -- no surface syntax for `μ(F)` until FIXF-8 (`μ( )`), and no column until FIXF-7
  | .fix _ => (.name {} "μ", [])
  | .set a => let (x, s) := oexpOf a; (.app {} "P" [x], s)
  -- no surface syntax for an `n`-tuple: displayed by B&dM's name `N`
  | .vec _ a => let (x, s) := oexpOf a; (.app {} "N" [x], s)
  | .nonEmpty a => let (x, s) := oexpOf a; (.app {} "L⁺" [x], s)
  | .bag a => let (x, s) := oexpOf a; (.app {} "Bag" [x], s)

/-- The bits of the float of `w` bytes nearest `±m·10^e` (`s` false) or `±m·10^(-e)` (`s` true): `OfScientific`,
    the reader of Lean's own float literals; `neg` its sign, so `-0.0` is the negative zero. -/
def floatBits (w : Nat) (neg : Bool) (m : Nat) (s : Bool) (e : Nat) : UInt64 :=
  if w == 4 then
    let x : Float32 := OfScientific.ofScientific m s e; (if neg then -x else x).toBits.toUInt64
  else
    let x : Float := OfScientific.ofScientific m s e; (if neg then -x else x).toBits

/-- The float of `w` bytes with bits `b` as its sign and `M`, `E`, its value `±M·2^E`; none at an infinity or a NaN
    (every exponent bit set). The fields are cut from the word as words: `b.toNat` of a negative float is past `2^63`. -/
def floatParts (w : Nat) (b : UInt64) : Option (Bool × Nat × Int) :=
  let (mb, eb) : UInt64 × UInt64 := if w == 4 then (23, 8) else (52, 11)
  let (fr, ex, neg) := (b &&& ((1 <<< mb) - 1), (b >>> mb) &&& ((1 <<< eb) - 1), (b >>> (mb + eb)) &&& 1 == 1)
  let bias : Int := ((1 <<< (eb - 1)) - 1 : UInt64).toNat
  if ex == (1 <<< eb) - 1 then none
  else if ex == 0 then some (neg, fr.toNat, 1 - bias - mb.toNat)
  else some (neg, (fr ||| (1 <<< mb)).toNat, ex.toNat - bias - mb.toNat)

/-- A number word's sign, `-`, which `Embed.wNeg` writes before the token, and its token. -/
def wordSign (w : String) : Bool × String :=
  match w.toList with | '-' :: cs => (true, String.ofList cs) | cs => (false, String.ofList cs)

/-- A number word's sign (`wordSign`) and its token as Lean reads a number
    literal: a whole number `k` as `(k, false, 0)`, a scientific one (`2.5`, `1e-3`, `1.5e10`) by
    `Syntax.decodeScientificLitVal?`, `m·10^(∓e)` as `(m, s, e)`. -/
def numParts (w : String) : Option (Bool × Nat × Bool × Nat) :=
  let (neg, d) := wordSign w
  match d.toNat? with
  | some k => some (neg, k, false, 0)
  | none => (Lean.Syntax.decodeScientificLitVal? d).map fun (m, s, e) => (neg, m, s, e)

/-- The atoms with a text form of q's besides the integer: a `date` written `2024.01.15`, a `datetime`
    `2024.01.15D12:30:00.5`, read by the CSV's reader of the atom (`Db.Csv.ymd`, `Db.Csv.stamp`, C.3) at the day's
    separator `.`, as the CSV: days, nanoseconds since 1970-01-01, proleptic Gregorian, years 0001–9999; a
    `char` written `"a"` or `"\ooo"`, a byte of a string literal (`charText`, `Tup.ofText`). The reader gives the
    word sign-extended to 64 bits, as `Db.Csv.intWord`; each is in its atom's range (`stamp` checks `i64`'s). -/
def qForm : Rel.QAtomicType → Option (String × (List UInt8 → Option UInt64))
  | .date => some ("day yyyy.mm.dd", fun f => (Db.Csv.ymd f).map (·.toInt64.toUInt64))
  | .datetime => some ("time yyyy.mm.ddDhh:mm:ss[.f]", Db.Csv.stamp)
  | .char => some ("char \"a\"", fun f => (charOf f).map (·.toInt64.toUInt64))
  | _ => none

/-- The word `w` stored at the atom `t` of the object `n` (`litLayout`): a float of `t`'s width read as Lean reads a
    float literal, a whole number included (`numParts`), normalised where it is produced (`QAtomicType.nonCanonical`: `-0.0`
    and a `-1e-400` that rounds to it are `0.0`); an integer in `t`'s range, written as one or in `t`'s `qForm`. An
    error names `w` and `n` where it is neither, or where it is no finite float: no literal writes an infinity or a NaN
    (NaN has no row). -/
def wordAt (p : Pos) (n : String) (t : Rel.QAtomicType) (w : String) : Except Err UInt64 :=
  let no := s!"'{w}' is not an element of {n}, an object of {atomName t}"
  match litLayout t with
  | none => throw ⟨p, s!"{n} is an object of {atomName t}, which has no literal"⟩
  | some (b, true, _) => match numParts w with
    | some (neg, m, s, e) =>
      -- a literal writes no NaN, so the one non-canonical word it can produce is the negative zero
      let x := if t.nonCanonical (floatBits b neg m s e) then floatBits b false m s e else floatBits b neg m s e
      if (floatParts b x).isSome then pure x else throw ⟨p, s!"{no}: it is beyond the range of {atomName t}"⟩
    | none => throw ⟨p, no⟩
  | some (b, false, sg) =>
    -- sign and magnitude (`Db.Csv.intWord`): an `Int` past `±2^31` is a GMP number
    let (neg, d) := wordSign w
    match d.toNat?, (qForm t).bind (·.2 (Db.Csv.bytes w)) with
    | some k, _ => match Db.Csv.intWord b sg neg k with
      | some x => pure x
      | none => let (lo, hi) : Int × Int := if sg then (-2 ^ (8 * b - 1), 2 ^ (8 * b - 1)) else (0, 2 ^ (8 * b))
        throw ⟨p, s!"{no}: it is not in {lo}…{hi - 1}"⟩
    | none, some x => pure x
    | none, none => throw ⟨p, match qForm t with
      | some (f, _) => s!"{no}: it is no integer and no {f} of the years 0001–9999 in the range of {atomName t}"
      | none => no⟩

/-- `D·10^k` with the trailing zeros of `D` moved into `k`. -/
def stripZeros : Nat → Nat → Int → Nat × Int
  | f + 1, D, k => if D % 10 == 0 && D != 0 then stripZeros f (D / 10) (k + 1) else (D, k)
  | 0, D, k => (D, k)

/-- The float of `w` bytes with bits `b` printed as the shortest decimal that reads back to `b` (`numParts`,
    `floatBits`): of the nearest decimals `D·10^k` with 1, 2, … significant digits, the first that reads back to the
    same bits (the longest, 9 or 17 digits, always does). Plain with a point where the leading digit's place is
    `10^-7 … 10^20` (`2.5`, `-0.0`, `100.0`), else with an exponent (`1.5e-8`, `1e21`). An infinity or a NaN, which
    no literal writes, prints as q prints it (`0w`, `-0w`, `0n`). -/
def floatText (w : Nat) (b : UInt64) : String :=
  match floatParts w b with
  | none => if b.toNat % 2 ^ (if w == 4 then 23 else 52) != 0 then "0n"
    else if b.toNat / 2 ^ (8 * w - 1) % 2 == 1 then "-0w" else "0w"
  | some (neg, 0, _) => if neg then "-0.0" else "0.0"
  | some (neg, M, E) =>
    let (num, den) : Nat × Nat := if E ≥ 0 then (M * 2 ^ E.toNat, 1) else (M, 2 ^ (-E).toNat)
    -- the place of the leading digit: `10^L ≤ num/den < 10^(L+1)`
    let L : Int := if num ≥ den then ((Nat.toDigits 10 (num / den)).length : Int) - 1
      else -((((Array.range 400).find? fun j => num * 10 ^ (j + 1) ≥ den).getD 400 : Nat) + 1 : Int)
    let near (d : Nat) : Nat × Int :=
      let k := L - d + 1
      let (a, c) := if k ≥ 0 then (num, den * 10 ^ k.toNat) else (num * 10 ^ (-k).toNat, den)
      ((2 * a + c) / (2 * c), k)
    let mx := if w == 4 then 9 else 17
    -- the `mx`-digit one is not read back: it always reads back
    let (D, k) := (((Array.range (mx - 1)).map (near ∘ (· + 1))).find? fun (D, k) => floatBits w neg D (k < 0) k.natAbs == b).getD (near mx)
    let (D, k) := stripZeros 20 D k
    let s := toString D
    let P : Int := (s.length : Int) - 1 + k
    let zeros (j : Nat) := String.ofList (List.replicate j '0')
    let body :=
      if -7 ≤ P ∧ P < 21 then
        if k ≥ 0 then s ++ zeros k.toNat ++ ".0"
        else if P ≥ 0 then String.ofList (s.toList.take (P.toNat + 1)) ++ "." ++ String.ofList (s.toList.drop (P.toNat + 1))
        else "0." ++ zeros ((-P).toNat - 1) ++ s
      else (if s.length == 1 then s else String.ofList (s.toList.take 1) ++ "." ++ String.ofList (s.toList.drop 1)) ++ s!"e{P}"
    (if neg then "-" else "") ++ body

/-- The stored word of an element of the atom `t`, as `Arr.ofFn` takes it (a symbol is its 8-byte id); none at `general`, which has none, and at a
    natural of `2^64` or more, which no u64 word holds. -/
def elWord : (t : Rel.QAtomicType) → (Obj.atom t).El → Option UInt64
  | .u1, x => some (if (x : Bool) then 1 else 0)
  | .u8, x | .char, x => some (x : UInt8).toUInt64
  | .i16, x => some (x : Int16).toUInt16.toUInt64
  | .i32, x | .date, x => some (x : Int32).toUInt32.toUInt64
  | .i8, x => some (x : Int8).toUInt8.toUInt64
  | .i64, x | .datetime, x => some (x : Int64).toUInt64
  | .f32, x => some (x : UInt32).toUInt64
  | .f64, x | .sym, x => some (x : UInt64)
  | .nat, x => if (x : Nat) < 2 ^ 64 then some (UInt64.ofNat x) else none
  | .general, _ => none

/-- The word `x` of the atom `t` printed as `wordAt` reads it back: a float by `floatText`, a temporal atom as q
    shows it (`Db.Csv.cell`, the CSV's one text of the atom; an out-of-range one as its integer), an integer by its
    value at `t`'s width and sign. -/
def wordText (t : Rel.QAtomicType) (x : UInt64) : String :=
  match (qForm t).bind fun _ => Db.Csv.cell (t, []) x with
  | some s => String.ofList (s.map (Char.ofNat ·.toNat))
  | none => match litLayout t with
    | some (b, true, _) => floatText b x
    -- cut and negated as words: `x.toNat` of a negative one is past `2^63`, a GMP number
    | some (b, false, sg) => let u := x &&& Column.ones (8 * b)
      if sg && u >>> (8 * b - 1).toUInt64 != 0 then s!"-{(0 - u) &&& Column.ones (8 * b)}" else toString u
    | none => "?"

/-- A declared object: what it stands for, and, for a base object, its elements and universe. -/
structure ObjInfo where
  ty : OTy
  elems : List String := []
  /-- The code each of `elems` is stored as, in order: `0…n−1` for `obj V = {…}`, the stored values for a disk one. -/
  codes : List Int64 := []
  range : Option (Int × Int) := none
  uni : Option ((m : USize) × Arr .i64 m) := none
  /-- An unbounded number object (`ObjDef.num`): every `Int64` an element, `𝟙` its universe. -/
  num : Bool := false
  /-- Its universe is an initial segment `0…k` of ℕ (a range from `0`, or named elements, coded `0…n−1`; or an
      object variable a call puts one at): there a row's `dfn` is its fused row cut to the universe (`build`). -/
  seg : Bool := false
  /-- An object variable of a definition elaborated once: its universe is the variable `k`, an argument of the
      definition's constant. -/
  uniVar : Option Nat := none
  /-- A theorem's object variable ranges over the whole object. Its universe in the denotation is `𝟙`. -/
  fullUniverse : Bool := false
  /-- An object variable of a definition elaborated once: a numeral there is the number, which each call checks its
      object holds (`build`'s `.call`). -/
  ovar : Bool := false
  /-- An object variable whose number checks (`numObj`, `$`'s `castOK`) are left to each use: the definition's
      verdict build (`Expand.once`), which is never emitted; each use builds the expansion, where they run. -/
  deferred : Bool := false
  /-- How it is stored: `.long` for a declared object (F6), `.atom t` for one declared `obj F : t`; `varObj k` for the
      object variable `k` of a constant generic over it. -/
  obj : Obj := .long
  /-- A schema's columns (`schema S = {…}`), `ty` their `Schema.objAt`; none for any other object. -/
  cols : Schema OTy := []

/-- The words of its elements in code order, where it has a finite list: the named ones, the integers of a range. -/
def ObjInfo.words (i : ObjInfo) : Option (List String) :=
  match i.range with
  | some (lo, hi) => some (rangeWords lo hi)
  | none => if i.elems.isEmpty then none else some i.elems

/-- The atoms a placeholder may be: every atom but `.long`'s, which the number verbs fix (`Tm.instObj.fixed`). -/
def varAtoms : List Rel.QAtomicType := [.general, .u1, .u8, .i16, .i32, .f32, .f64, .char, .sym,
  .i8, .date, .datetime, .nat]

mutual
/-- The atoms at the leaves of `A`. -/
def _root_.Rel.Obj.atoms : Obj → List Rel.QAtomicType
  | .atom t => [t]
  | .prod a b | .sum a b => a.atoms ++ b.atoms
  | .arr b => b.atoms
  | .one => []
  | .fix F => F.atoms
  | .set b | .nonEmpty b | .vec _ b | .bag b => b.atoms

/-- The atoms of the constants of `F`. -/
def PF.atoms : {b : Bool} → PF Obj b → List Rel.QAtomicType
  | _, .one | _, .X _ => []
  | _, .const A => A.atoms
  | _, .sum f g _ | _, .prod f g _ => f.atoms ++ g.atoms
end

/-- The placeholders of a constant built where `objs` are declared: the `varAtoms` none of them is stored at, so
    no object its body can name is taken for one of its variables (`Obj.inst`), whatever atom it is stored at. -/
def placeholdersOf (objs : List (String × ObjInfo)) : List Rel.QAtomicType :=
  varAtoms.filter fun t => !objs.any fun (_, i) => i.obj.atoms.contains t

/-- The placeholder of the object variable `k` among `ph`; none past `ph`. -/
def varObj (ph : List Rel.QAtomicType) (k : Nat) : Option Obj := ph[k]?.map .atom

deriving instance Repr for Rel.Lang.PF, Rel.Obj

mutual
/-- `A` with the placeholder `ph[k]` of each object variable `k` replaced by `σ[k]`, kept where `σ` has none. An
    atom outside `varAtoms` is no placeholder whatever `ph` holds, so `.long` is kept by every `ph`. -/
-- v4.33 checks implicit arguments at `.implicit`: a term at `Tm (A.inst ph σ) _` meets one at the unfolded object
@[implicit_reducible] def _root_.Rel.Obj.inst (ph : List Rel.QAtomicType) (σ : List Obj) : Obj → Obj
  -- `.long` by pattern, not by `varAtoms.idxOf?`: a pattern reduces at `.implicit`, so `cast_eq` meets `Tm.instObj.fixed`
  | .atom .i64 => .atom .i64
  | .atom t => match ph.idxOf? t with | some k => σ.getD k (.atom t) | none => .atom t
  | .prod a b => .prod (a.inst ph σ) (b.inst ph σ)
  | .arr b => .arr (b.inst ph σ)
  | .sum a b => .sum (a.inst ph σ) (b.inst ph σ)
  | .one => .one
  | .fix F => .fix (F.inst ph σ)
  | .set b => .set (b.inst ph σ)
  | .vec n b => .vec n (b.inst ph σ)
  | .bag b => .bag (b.inst ph σ)
  | .nonEmpty b => .nonEmpty (b.inst ph σ)

/-- `F` with `Obj.inst` applied to the objects of its constants. -/
def PF.inst (ph : List Rel.QAtomicType) (σ : List Obj) : {b : Bool} → PF Obj b → PF Obj b
  | _, .one => .one
  | _, .X i => .X i
  | _, .const A => .const (A.inst ph σ)
  | _, .sum f g h => .sum (f.inst ph σ) (g.inst ph σ) h
  | _, .prod f g h => .prod (f.inst ph σ) (g.inst ph σ) h
end

/-- `t`, built at the placeholders, at the objects `σ` (`Obj.inst`): a definition's body at a call's objects. A
    node whose objects are fixed (a table, a universe, the number verbs at `.long`) keeps them, else the error
    names them. -/
def Tm.instObj (ph : List Rel.QAtomicType) (σ : List Obj) : {A B : Obj} → Tm A B →
    Except String (Tm (A.inst ph σ) (B.inst ph σ))
  | _, _, .val R => fixed (.val R)
  | _, _, .uni U => fixed (.uni U)
  | _, _, .zero => pure .zero
  | _, _, .id => pure .id
  | _, _, .top V => return .top (← V.instObj ph σ)
  | _, _, .outl => pure .outl
  | _, _, .outr => pure .outr
  | _, _, t@(.pi ..) => fixed t
  | _, _, .comp R S => return .comp (← R.instObj ph σ) (← S.instObj ph σ)
  | _, _, .conv R => return .conv (← R.instObj ph σ)
  | _, _, .meet R S => return .meet (← R.instObj ph σ) (← S.instObj ph σ)
  | _, _, .join R S => return .join (← R.instObj ph σ) (← S.instObj ph σ)
  | _, _, .diff R S => return .diff (← R.instObj ph σ) (← S.instObj ph σ)
  | _, _, .ldiv R S U V => return .ldiv (← R.instObj ph σ) (← S.instObj ph σ) (← U.instObj ph σ) (← V.instObj ph σ)
  | _, _, .rdiv R S U V => return .rdiv (← R.instObj ph σ) (← S.instObj ph σ) (← U.instObj ph σ) (← V.instObj ph σ)
  | _, _, .pair R S => return .pair (← R.instObj ph σ) (← S.instObj ph σ)
  | _, _, .lam R => return .lam (← R.instObj ph σ)
  | _, _, .mem => pure .mem
  | _, _, .inl => pure .inl
  | _, _, .inr => pure .inr
  | _, _, .alpha F h => fixed (.alpha F h)
  | _, _, .prim r => pure (.prim r)
  | _, _, .foldr e S => return .foldr (← e.instObj ph σ) (← S.instObj ph σ)
  | _, _, .fold e S => return .fold (← e.instObj ph σ) (← S.instObj ph σ)
  | _, _, .var k => pure (.var k)
  | _, _, .call ks c cv os b => return .call ks c cv (os.map (·.inst ph σ)) (← b.instObj ph σ)
  | _, _, .arg f x => return .arg (← f.instObj ph σ) (← x.instObj ph σ)
  | _, _, .nu k S b => return .nu k (← S.instObj ph σ) (← b.instObj ph σ)
  | _, _, .mu k w n b => return .mu k w n (← b.instObj ph σ)
  | _, _, .hylo k w b => return .hylo k w (← b.instObj ph σ)
where
  /-- `t` at objects `X ⟶ Y` that `σ` must keep: decided, as `Obj.inst` reads `varAtoms` by search. -/
  fixed {X Y : Obj} (t : Tm X Y) : Except String (Tm (X.inst ph σ) (Y.inst ph σ)) :=
    if h : X.inst ph σ = X ∧ Y.inst ph σ = Y then pure (cast (by rw [h.1, h.2]) t) else
      throw s!"a table, a universe or a number verb at {repr X} ⟶ {repr Y}, objects the call changes"
  /-- `fixed` backwards: a part of such a node. -/
  back {X Y : Obj} (t : Tm (X.inst ph σ) (Y.inst ph σ)) : Except String (Tm X Y) :=
    if h : X.inst ph σ = X ∧ Y.inst ph σ = Y then pure (cast (by rw [h.1, h.2]) t) else
      throw s!"a table, a universe or a number verb at {repr X} ⟶ {repr Y}, objects the call changes"

abbrev Objs := List (String × ObjInfo)

/-- The universe of an object, when every base object in it has one (§a): `cross` of a product's, the two
    sides of a sum's; an `arr` has none. Whether it has one is decided here; its values are built when a reader
    forces the thunk, so an object whose universe is past `crossMax` costs nothing until a term reads it. -/
def uniOf (objs : Objs) : OTy → Option ((A : Obj) × Thunk (Except String ((m : USize) × Vals A m)))
  | .base n => do
    let i ← objs.lookup n; let ⟨m, U⟩ ← i.uni
    match i.obj with | .one => pure ⟨.one, .pure (.ok ⟨m, ()⟩)⟩ | _ => pure ⟨.long, .pure (.ok ⟨m, U⟩)⟩
  | .prod a b => do
    let ⟨A, ua⟩ ← uniOf objs a; let ⟨B, ub⟩ ← uniOf objs b
    pure ⟨.prod A B, .mk fun _ => do
      let ⟨_, Ua⟩ ← ua.get; let ⟨_, Ub⟩ ← ub.get
      let ⟨_, x, y⟩ ← (Vals.cross Ua Ub).mapError (s!"the universe of {a} × {b}: {·}")
      pure ⟨_, (x, y)⟩⟩
  | .sum a b => do
    let ⟨A, ua⟩ ← uniOf objs a; let ⟨B, ub⟩ ← uniOf objs b
    pure ⟨.sum A B, .mk fun _ => do
      let ⟨_, Ua⟩ ← ua.get; let ⟨_, Ub⟩ ← ub.get
      -- the values of `inl` on `Ua` and of `inr` on `Ub`: `ran(inl) ∪ ran(inr)`
      let U ← (show Except String (Tab (.sum A B) (.sum A B)) from do
        Tab.union (← Tab.ran (← Tab.inl (B := B) Ua)) (← Tab.ran (← Tab.inr (A := A) Ub))).mapError
        (s!"the universe of {a} + {b}: {·}")
      pure ⟨_, U.key⟩⟩
  | _ => none

/-- The rounds a `μ` runs at most when an object of it has no universe: Kleene rounds from `𝟘` stop at the least
    fixed point whatever the object, but an array object may grow every round; a run that reaches the cap fails. -/
def muCap : Nat := 1024

/-- The element count of `uniOf objs o`, read off the declared universes without building the product's. -/
def uniSize (objs : Objs) : OTy → Option Nat
  | .base n => do let ⟨m, _⟩ ← (← objs.lookup n).uni; pure m.toNat
  | .prod a b => do pure ((← uniSize objs a) * (← uniSize objs b))
  | .sum a b => do pure ((← uniSize objs a) + (← uniSize objs b))
  | _ => none

/-! ### The typed surface term -/

/-- A term typed but not yet built: the core operators, object variables on the constants. `close` marks a
    place whose term is read whole — no left context, or an operator that is not local (§a): its term runs on
    its source's universe when it needs keys, `why` naming that operator in the error when there is none.
    `tm` is a built term, a definition's; `c` the closed definition's constant, which a build for the denotation
    (`calls`) reads as its nullary call. -/
inductive Pre
  | tm (r : Res) (c : Option Lean.Name := none)
  | zero (a b : OTy)
  | id (a : OTy)
  | top (p : Pos) (a b : OTy) (tgt : Option Pre)
  | outl (a b : OTy)
  | outr (a b : OTy)
  | comp (p q : Pre)
  | conv (p : Pre)
  | meet (p q : Pre)
  | join (p q : Pre)
  | diff (p q : Pre)
  | dom (p : Pre)
  | ran (p : Pre)
  | ldiv (pos : Pos) (p q : Pre) (b c : OTy)
  | rdiv (pos : Pos) (p q : Pre) (a b : OTy)
  | pair (p q : Pre)
  | prod (p q : Pre)
  | lam (p : Pre)
  /-- A resolved power-relator call and its argument, for the map fusion in execution. -/
  | power (arg body : Pre)
  | nil (a b : OTy)
  /-- `∋ : s ⟶ b`, read from its source `s` in `build` once the context settled it (`settleMem`): on `P(b)` the
      relator's `elems ∋` (`elemsDen_memDen`), else the array's. -/
  | mem (s b : OTy)
  /-- `set` where the object `s` is `P(b)`, else `list`: an operator chosen by a type the context may fix after it is
      elaborated (`R÷∋`, `binary`), read from `s` in `build` once the whole term is unified, as `alpha` and `mem`. -/
  | setOr (s : OTy) (set list : Pre)
  | inl (a b : OTy)
  | inr (a b : OTy)
  /-- The row `r` of `prims` at `s ⟶ t`, an instance of its type, given the relations `args` (`Prim.inst`); `q` the
      call of the definition whose constant is `r`'s (`Prim.prelude`, `Expand.useDef`), which `build` runs where the
      row is not its meaning (tm-minimal §6); `none` for a row no definition names. -/
  | prim (r : Prim) (args : List Pre) (s t : OTy) (q : Option Pre)
  | succ (pos : Pos) (n : OTy)
  | arith (pos : Pos) (k : UInt8) (n : OTy)
  /-- `≤` at the object `n`; `rk` `rank(D)` for the program's dictionary `D`, which `n` = `sym` orders by (`symOrd`);
      `df` the prelude's order test at `n×n`, the definition `<` runs through at an object that is no atom. -/
  | leq (pos : Pos) (n : OTy) (rk : Option Pre) (df : Option Pre)
  | lt (pos : Pos) (n : OTy) (rk : Option Pre) (df : Option Pre)
  /-- The `asc` row `q` (`.prim`), `rk` as in `leq`: at `sym` its set is numbered by text order (`symOrd`). -/
  | ranked (q : Pre) (rk : Option Pre)
  | fold (right : Bool) (e s : Pre)
  /-- `α : s ⟶ t`, the constructor of `t`: `Tm.alpha F` where `t` is `fix F`, else `list`, the array's `[nil, cons]`; read
      from `t` in `build`, after the objects are unified (`constant`). `list` is none for an `α` that is `fix F`'s
      by construction (`elabFold`). -/
  | alpha (t : OTy) (list : Option Pre)
  /-- A literal; `gd` the generic definition whose body holds it (`Env.gdef`), where its numerals' objects are
      the call's, checked at each call. -/
  | lit (pos : Pos) (a b : OTy) (ps : List (Tup × Tup)) (gd : Option String)
  | close (pos : Pos) (p : Pre) (a : OTy) (why : String)
  /-- The variable `k` of a fixed point `X : a ⟶ b`, at the place `pos` it is used; or a constant's parameter,
      its argument's form (`Form`): closed (`none`), run on demand (`some false`), tested on pairs and never run
      (`some true`). -/
  | var (pos : Pos) (k : Nat) (a b : OTy) (tst : Option Bool)
  /-- `μX : body` (`least`) or `νX : body`, `X` the variable `k` written `x`; `S` the meet of `body`'s conjuncts that
      do not mention `X`, a `ν`'s start. -/
  | fix (pos : Pos) (least : Bool) (k : Nat) (x : String) (S : Option Pre) (body : Pre) (a b : OTy)
  /-- `hylo(c, S)`, `c` at `pos`, where a cycle of `c` is reported: `body` the `μX : c G(X) S` it is, `X` the variable
      `k`; its children, `c` then `G`'s membership, are `Tm.kids` of the built body. -/
  | hylo (pos : Pos) (k : Nat) (body : Pre) (a b : OTy)
  /-- The constant `c` at `pos`, at the objects `us` of its object variables, each with whether `c` is generic
      over it and whether `c` reads its universe, and the arguments `args`, each passed as its pair test where
      `ts` says so (`Form`); `body` the constant's body at its placeholders `ph` (`Once.ph`), `ks` the variables the
      arguments bind (`Once.binds`), `cv` its converse's constant (`Tm.call`); `tst`: `c` is the pair test
      of a body that only tests (§a). `alt` the definition's body expanded at the use, which every analysis reads and
      `build` runs where the constant does not serve the call or `body` reads each parameter at most once (rule L,
      `Tm.uses`). -/
  | call (pos : Pos) (c : Lean.Name) (us : List (OTy × Bool × Bool)) (args : List Pre) (ts : List Bool) (alt : Pre)
      (a b : OTy)
      (ks : List Nat) (ph : List Rel.QAtomicType) (body : Res) (cv : Option Lean.Name) (tst : Bool)
  /-- The definition `c`'s body elaborated at the use once, each parameter the variable of `ks` (`Tm.call`), applied to
      `args`, each built once (`Code.args`): `cl` with every parameter read closed, `od` with every one run on
      demand. `alt` the expansion, the arguments put in place of the variables, which every analysis reads and
      `build` runs where the call does not build or the body reads each parameter at most once (rule L, `Tm.uses`). -/
  | callE (pos : Pos) (c : String) (ks : List Nat) (args : List Pre) (alt cl od : Pre) (a b : OTy)

instance : Inhabited Pre := ⟨.id (.base "")⟩

/-- `R/S : a ⟶ b` with its operands read whole (`close`), as `/` elaborates. -/
def Pre.rdivWhole (pos : Pos) (r s : Pre) (a b : OTy) : Pre :=
  let w := "R/S reads its operands whole outside a meet with a term run on demand"
  .rdiv pos (.close pos r a w) (.close pos s b w) a b

/-- Symmetric division `R÷S : a ⟶ b` is its definition `R/S ∩ (S/R)°` (architecture §1), not a node of its own: `x`
    to `y` when `R x` and `S y` are one image, within the universes (`Tm.symDiv_den`). -/
def Pre.symDiv (pos : Pos) (r s : Pre) (a b : OTy) : Pre :=
  .meet (.rdivWhole pos r s a b) (.conv (.rdivWhole pos s r b a))

/-- `setify = Λ(∋)`: a list to the set of its members. -/
def Pre.setify (b : OTy) : Pre := .prim setifyRow [] (.arr b) (.set b) none

/-- The composition's last `q setify elems` read back as `q`, where `q`'s target array is already ascending: `Λ`'s
    (`Tm.lam_elems_den`) or a `sorted` row's (`Prim.sorted_ok`); the factors before it keep their association. -/
def Pre.lamList? : Pre → Option Pre
  | .comp q (.prim r [] _ _ none) =>
    let sorted := match q with | .lam _ => true | .prim row [] _ _ _ => row.sorted | _ => false
    if r.sym == setifyRow.sym && sorted then some q else none
  | .comp q r => (Pre.comp q) <$> r.lamList?
  | _ => none

def Pre.compFuse (q r : Pre) : Pre :=
  match r with
  | .prim row [] _ _ none => if row.sym == elemsRow.sym then q.lamList?.getD (.comp q r) else .comp q r
  | _ => .comp q r

/-- `[R,S] : a + b ⟶ _` is its definition `inl°R ∪ inr°S` (architecture §1, §7), not a node of its own: each part
    runs on the values of its summand in demand (`Tab.inlConv`), and is covered by the laws of `∪`, `≫` and the rows. -/
def Pre.junc (r s : Pre) (a b : OTy) : Pre :=
  .join (.comp (.conv (.inl a b)) r) (.comp (.conv (.inr a b)) s)

/-- The `why` of a top-level term's `close`. -/
def noLeft : String := "the term here needs keys and has no left context"

/-! ### Object variables -/

/-- The form of an argument at a call (module design §5 M): closed (`none`), run on the keys in demand
    (`some false`), tested on pairs (`some true`, its pair test, §a); or a family whose index is the class `i` among
    the call's indices (§e). Part of the constant's signature. -/
abbrev Form := Option Bool × Option Nat

/-- What a call needs of a constant (the registry), read off its `Once` by `sigOf`. -/
structure Sig where
  /-- The constant. -/
  const : Lean.Name
  /-- Per object variable, whether it is generic over it and whether it reads its universe. -/
  vars : List (Bool × Bool)
  /-- Whether it is a pair test. -/
  tst : Bool
  /-- Whether a family result `I ⟶ a×b` is its keyed form `I×a ⟶ b` (`keyed`). -/
  kf : Bool
  deriving Inhabited, Repr, BEq

/-- A definition elaborated once at its arguments' forms (`once`). Not an extension of `Sig`: a `Sig` is computed
    from it (`sigOf`), its universes read and converse taken from the body. -/
structure Once where
  /-- Its registry key (`formKey`). -/
  key : Lean.Name
  /-- Its constant. -/
  const : Lean.Name
  /-- Per object variable whether the constant is generic over it (the variables' universes are the term
      variables `0 … n-1`). -/
  gen : List Bool
  /-- The atoms its variables are built at (`placeholdersOf`), the `k`-th the variable `k`'s: none is an atom an
      object its body names is stored at. -/
  ph : List Rel.QAtomicType
  /-- Its parameters' objects and demand bits as the constant takes them (the variables from `n` on). -/
  params : List (Obj × Obj × Bool)
  /-- Its parameters' forms (`Form`'s first part): `convOf` reads which run on demand. -/
  forms : List (Option Bool)
  /-- Its body. -/
  res : Res
  /-- Its body built for its denotation (`build`'s `calls`): the uses of constants stay calls, for `Embed.genRel`; the
      refusal where a kept call does not build (a converse not run on demand), and `genRel` takes the run body. -/
  den : Except Err Res
  /-- Whether that body is its pair test (it builds no relation, §a). -/
  tst : Bool
  /-- Whether it is a family's keyed form. -/
  kf : Bool
  /-- Per object variable, whether its universe was read on demand when the body was built (`once`'s `nb`). -/
  uni : List Bool

/-- The variables of `o`'s body its arguments bind, in the order a call gives them (`callArgs`): the universes it
    reads, then its parameters. -/
def Once.binds (o : Once) : List Nat :=
  (List.range o.gen.length).filter o.res.2.2.fv.contains ++ (List.range o.params.length).map (o.gen.length + ·)

/-- The bits `o`'s body was built under: the universe of object variable `k` is the variable `k`, its bit `uni`'s;
    parameter `i` is the variable `gen.length + i`, its bit `params`' third. -/
def Once.dem (o : Once) : Dem := fun k =>
  if k < o.gen.length then o.uni.getD k false else ((o.params[k - o.gen.length]?).map (·.2.2)).getD false

/-- A use at `p` of the generic definition `n : sig` (`mkDef`): its object variables at the use, `us`, and its
    expansion's nodes `xs`, whose number checks run once the context has solved `us` (`settleUses`). -/
structure Use where
  p : Pos
  n : String
  sig : String
  us : List (String × OTy)
  xs : List Pre
  /-- The row node the use runs as (`useDef`): where it runs as itself (`Pre.textAt` false) its number checks are the
      row's, never its definition's, which does not run (`sum` at a product of number objects has no `plus`). -/
  row : Option Pre := none
  /-- The imported definitions whose bodies this use sits in, innermost first, as `in `c`: `; their lines are not named: a
      body's position is its own file's, and the error is at the call in the program being read. -/
  ctx : String := ""

structure St where
  /-- The uses whose object variables the context solves after they return, an expected type at the use: a
      variable only the definition's result names (`mkDef`), checked once the term is elaborated (`settleUses`). -/
  uses : List Use := []
  /-- The fixed points so far: the next one's variable. -/
  fixes : Nat := 0
  /-- The constants built so far at the forms the program's calls take, in the order `emit` adds them. -/
  specs : List Once := []
  /-- The objects of the program elaborating, where a call tries its arguments' forms (`callDef`): a definition's
      own scope does not hold the caller's objects nor the universes of its object variables. -/
  objs : Objs := []
  /-- The argument each variable of a call's body (`callOf`) stands for, outer calls' variables put in place: a
      call in that body picks its arguments' forms by what they compute (`Expand.callDef`), as its expansion does. -/
  args : List (Nat × Pre) := []
  /-- The object metavariables `fresh` made, newest first: `generalise` reads the ones a body made, a prefix, where
      listing the whole metavariable context at each definition cost the square of the program's size. -/
  made : List Lean.MVarId := []
  /-- The terms are typed for their denotation only (a theorem's, `top`'s `den`): a definition used there is its body
      elaborated again, built as the theorem's own lines are, never its run-mode build, so `≜` sees one term. -/
  den : Bool := false
  /-- The row the definition applied next runs as (`useDef`), taken by `mkDef` as it starts, so its body's calls see none. -/
  row : Option Prim := none
  /-- The use's objects at the number objects of the definition being expanded, by `objKey` (`bind`, `mkDef`). -/
  objAt : List (String × OTy) := []

/-- Elaboration outside a term: the program's error, over Lean's metavariables. -/
abbrev EM := ExceptT Err Lean.Meta.MetaM

/-- The elaborator: its object variables are Lean's metavariables, solved by Lean's unifier (`unify`). -/
abbrev M := StateT St EM

-- `throw`, `try … catch` here are the program's `Err`, not the `Exception` of the `MetaM` under it
instance (priority := high) : MonadExcept Err EM := { throw := throwThe Err, tryCatch := tryCatchThe Err }
instance (priority := high) : MonadExcept Err M := { throw := throwThe Err, tryCatch := tryCatchThe Err }

def fresh : M OTy := do
  let m ← Lean.mkFreshMVarId
  discard <| Lean.Meta.mkFreshExprMVarWithId m (some (.const ``Obj []))
  modify fun st => { st with made := m :: st.made }
  pure (.mv m)

/-- `x` with the variables it binds (`St.fixes`) and their arguments (`St.args`) given back after it: a binder's
    number is the count of binders around it, not of those elaborated before it, so every use of a definition numbers
    its `where` items, calls and fixed points alike, and the two sides of a step share their context (`holes`). -/
def inScope {α : Type} (x : M α) : M α := do
  let st ← get
  let r ← x
  modify fun s => { s with fixes := st.fixes, args := st.args }
  pure r

/-- `o` with every solved variable replaced, as the metavariable context `mc` has them. -/
def zonk (mc : Lean.MetavarContext) (o : OTy) : OTy := .ofExpr (Lean.instantiateMVarsCore mc o.toExpr).1

/-- `x` and `y` made one object by Lean's unifier, which leaves the variables as they were when it fails. -/
def defEq (x y : OTy) : M Bool := Lean.Meta.isDefEq x.toExpr y.toExpr

/-- The parts of `x` and `y` that unify, unified: what a failed `defEq` of the whole rolled back. -/
partial def defEqParts : OTy → OTy → M Unit
  | .prod a b, .prod c d | .sum a b, .sum c d => do defEqParts a c; defEqParts b d
  | .arr a, .arr c | .set a, .set c => defEqParts a c
  | a, c => discard (defEq a c)

/-- The three list forms of a declared `fix(F)`: `1 + A×X` (cons), `1 + X×A` (snoc), `A + A×X` (non-empty). -/
inductive ListView | cons | snoc | nonEmpty deriving BEq

/-- `F` read as one of the three list forms, with its payload `A`; the number of `X` is not read (one position). -/
def PF.listView (isUnit : OTy → Bool) : PF OTy true → Option (ListView × OTy)
  | .sum e (.prod (.const A) (.X _) _) _ => match e with
    | .one => some (.cons, A)
    | .const B => if isUnit B then some (.cons, A) else if B == A then some (.nonEmpty, A) else Option.none
    | _ => Option.none
  | .sum e (.prod (.X _) (.const A) _) _ => match e with
    | .one => some (.snoc, A)
    | .const B => if isUnit B then some (.snoc, A) else Option.none
    | _ => Option.none
  | _ => Option.none

/-- `L⁺(A) = μ(A + A×X)`, one form for every declaration of it: `X 0` whatever position the declaration's `X` had,
    so two declarations, and a row's `L⁺(B)` (`oty`), are one object to `defEq`. -/
def OTy.nonEmpty (a : OTy) : OTy := .fix (.sum (.const a) (.prod (.const a) (.X 0) rfl) rfl)

/-- The declared object stored as `Obj.one` (`oty` accepted `F` with `env.one`, a one-element object). -/
def unitIn (objs : Objs) : OTy → Bool
  | .base n => (objs.lookup n).any (·.obj matches .one)
  | _ => false

/-- Whether `x` and `y` differ somewhere as an array against `L⁺(A)`, in either order: the callers' found/expected
    order says nothing about which side a composition gives (`the source of the right factor` is found). -/
partial def arrNonEmpty (u : OTy → Bool) : OTy → OTy → Bool
  | .prod a b, .prod c d | .sum a b, .sum c d => arrNonEmpty u a c || arrNonEmpty u b d
  | .arr a, .arr c | .set a, .set c => arrNonEmpty u a c
  | .arr _, .fix F | .fix F, .arr _ => (F.listView u).any (·.1 == .nonEmpty)
  | _, _ => false

/-- Unify `x` (found) with `y` (expected); the error names both with every part that does unify filled in
    (`defEqParts`), so a mismatch shows the objects that differ, never the variables left open by the rollback. An
    array against `L⁺(A)` names the row that converts. -/
def unify (p : Pos) (what : String) (x y : OTy) : M Unit := do
  unless ← defEq x y do
    defEqParts x y
    let mc ← Lean.getMCtx
    if arrNonEmpty (unitIn (← get).objs) (zonk mc x) (zonk mc y) then
      throw ⟨p, s!"{what}: [A] is an array, L⁺(A) holds the non-empty lists; write `toNonEmpty`"⟩
    throw ⟨p, s!"{what}: found {zonk mc x}, expected {zonk mc y}"⟩

/-- Where a match that fails part way goes back to: the elaborator's state and Lean's metavariables. -/
def save : M (St × Lean.Meta.SavedState) := return (← get, ← Lean.Meta.saveState)

def restore (s : St × Lean.Meta.SavedState) : M Unit := do set s.1; s.2.restore

/-! ### Fixed points: where the variable occurs -/

/-- How a term reads one of its parts: monotonically, antitonically (`what` names the place), or neither (`op`,
    an operator not monotonic in its argument). -/
inductive Pol
  | mono
  | anti (what : String)
  | not (op : String)

/-- `x` with its positions through `fp` and its parts through `f`, one level down, `f` told how `x` reads each
    part, or `none` for a copy of a part `x` reads elsewhere: a call's arguments (in `alt`), a `ν`'s start (the
    conjuncts of its body). Every walk over `Pre` is an instance (`parts`, `at`, `openSrcs`). -/
def Pre.traverse {m : Type → Type} [Monad m] (fp : Pos → m Pos) (f : Option Pol → Pre → m Pre) (x : Pre) :
    m Pre :=
  let mo := f (some .mono)
  match x with
  | .top q a b t => return .top (← fp q) a b (← t.mapM mo)
  | .comp x y => return .comp (← mo x) (← mo y)
  | .conv x => return .conv (← mo x)
  | .meet x y => return .meet (← mo x) (← mo y)
  | .join x y => return .join (← mo x) (← mo y)
  | .diff x y => return .diff (← mo x) (← f (some (.anti "the right operand of −")) y)
  | .dom x => return .dom (← mo x)
  | .ran x => return .ran (← mo x)
  | .ldiv q x y b c => return .ldiv (← fp q) (← f (some (.anti "the left operand of \\")) x) (← mo y) b c
  | .rdiv q x y a b => return .rdiv (← fp q) (← mo x) (← f (some (.anti "the right operand of /")) y) a b
  | .pair x y => return .pair (← mo x) (← mo y)
  | .prod x y => return .prod (← mo x) (← mo y)
  | .power x b => return .power (← f none x) (← mo b)
  | .lam x => return .lam (← f (some (.not "Λ")) x)
  | .prim r xs s t q => return .prim r (← xs.mapM (f (some (if r.mono then .mono else .not r.sym)))) s t (← q.mapM (f none))
  | .succ q n => return .succ (← fp q) n
  | .arith q k n => return .arith (← fp q) k n
  | .leq q n r d => return .leq (← fp q) n (← r.mapM mo) (← d.mapM mo)
  | .lt q n r d => return .lt (← fp q) n (← r.mapM mo) (← d.mapM mo)
  | .ranked q r => return .ranked (← mo q) (← r.mapM mo)
  | .fold d e s => return .fold d (← mo e) (← mo s)
  | .alpha t l => return .alpha t (← l.mapM mo)
  | .setOr s x y => return .setOr s (← mo x) (← mo y)
  | .lit q a b ps gd => return .lit (← fp q) a b ps gd
  | .close q x a why => return .close (← fp q) (← mo x) a why
  | .var q k a b t => return .var (← fp q) k a b t
  | .fix q l k x S y a b => return .fix (← fp q) l k x (← S.mapM (f none)) (← mo y) a b
  | .hylo q k x a b => return .hylo (← fp q) k (← mo x) a b
  | .call q c us xs ts alt a b ks ph t cv tst =>
    return .call (← fp q) c us (← xs.mapM (f none)) ts (← mo alt) a b ks ph t cv tst
  | .callE q c ks xs alt cl od a b =>
    -- `cl` and `od` read no variable but `ks` (the call binds every name in scope), so a walk stops at them
    return .callE (← fp q) c ks (← xs.mapM (f none)) (← mo alt) cl od a b
  | x => pure x

/-- The parts of `x`, each with how `x` reads it. A definition's body is expanded at its use, so the prelude's
    and the program's definitions need no rule of their own. -/
def Pre.parts (x : Pre) : List (Pre × Pol) :=
  (Id.run ((x.traverse (m := StateM (List (Pre × Pol))) pure fun pol y => do
    if let some pol := pol then modify (· ++ [(y, pol)])
    pure y).run [])).2

/-- `Pre.rewrite`, each node visited once per address: an expansion holds each argument once per use (`callOf`'s
    `alt`), so nested definitions share subterms and a walk of the tree is exponential in the nesting. -/
unsafe def Pre.rewriteShared (fp : Pos → Pos) (g : Pre → Option Pre) (post : Pre → Pre → Pre) (x : Pre) : Pre :=
  (go x).run' {}
where go (y : Pre) : StateM (Std.HashMap USize Pre) Pre := do
  if let some z := (← get)[ptrAddrUnsafe y]? then return z
  let z ← match g y with | some z => pure z | none => post y <$> y.traverse (pure ∘ fp) fun _ c => go c
  modifyGet fun m => (z, m.insert (ptrAddrUnsafe y) z)

/-- `x` with each node `g` names replaced, every other rebuilt from its parts with its positions through `fp`, then
    `post` given the node and its rebuilt copy. -/
@[implemented_by Pre.rewriteShared]
partial def Pre.rewrite (fp : Pos → Pos) (g : Pre → Option Pre) (post : Pre → Pre → Pre) (x : Pre) : Pre :=
  match g x with
  | some z => z
  | none => post x (Id.run (x.traverse (pure ∘ fp) fun _ y => pure (y.rewrite fp g post)))

/-- `x` with every position `p`: a prelude body at its use, so an error `build` raises in it is at the use (§c). -/
def Pre.at (p : Pos) (x : Pre) : Pre := x.rewrite (fun _ => p) (fun _ => none) fun _ z => z

/-- Every part of `x`, whatever `x` reads it as: a call's arguments too, which `parts` leaves out. -/
def Pre.kids (x : Pre) : List Pre :=
  Id.run ((x.traverse (m := StateM (List Pre)) pure fun _ y => do modify (· ++ [y]); pure y).run []).2

/-- What `g` emits at each node, then at the nodes it names under it, depth first: `g y = (emitted, nodes to go on
    at)`. A walk whose result at a node depends on the node alone is an instance (`openSrcs`, `lits`, `nodes`, `occ`,
    `onDemand`, `demVars`, `nums`); one that reads the path to the node (`polarity`) is not. -/
unsafe def Pre.foldSharedU {α : Type} (g : Pre → List α × List Pre) (x : Pre) : List α :=
  (go x).run' {}
where go (y : Pre) : StateM (Std.HashSet USize) (List α) := do
  if (← get).contains (ptrAddrUnsafe y) then return []
  modify (·.insert (ptrAddrUnsafe y))
  let (r, cs) := g y
  return r ++ (← cs.mapM go).flatten

/-- `Pre.foldSharedU` in the spec: each node once per address, as `rewriteShared`: an expansion holds each argument
    once per use (`callOf`'s `alt`), so a walk of the tree is exponential in the definitions' nesting. A node reached
    twice emits once; every reader (a `forM`, a membership or `any` test, `findSome?`) is the same either way. -/
@[implemented_by Pre.foldSharedU]
partial def Pre.foldShared {α : Type} (g : Pre → List α × List Pre) (x : Pre) : List α :=
  let (r, cs) := g x
  r ++ cs.flatMap (·.foldShared g)

/-- The parts `parts` names, without their polarity: where a walk goes on unless it says otherwise. -/
def Pre.subs (x : Pre) : List Pre := x.parts.map (·.1)

/-- The sources in `x` that `settleOpen` settles last, a definition's body at its use included: each `nil`'s (a node,
    or a row with an open source, `Prim.openSrc`), with `none`, and each `∋`'s, with its element `b`. -/
def Pre.openSrcs (x : Pre) : List (OTy × Option OTy) :=
  x.foldShared fun
    | .nil a _ => ([(a, none)], []) | .mem s b => ([(s, some b)], [])
    | y@(.prim r _ s _ _) => ((if r.openSrc then [(s, none)] else []), y.subs) | y => ([], y.subs)

/-- `x` and every node under it, a call's expansion included. -/
def Pre.nodes (x : Pre) : List Pre := x.foldShared fun y => ([y], y.subs)

/-- The objects a node reads directly, before visiting its subterms. -/
def Pre.objects : Pre → List OTy
  | .zero a b | .top _ a b _ | .outl a b | .outr a b | .ldiv _ _ _ a b | .rdiv _ _ _ a b
  | .nil a b | .inl a b | .inr a b | .prim _ _ a b _ | .lit _ a b _ _ | .var _ _ a b _
  | .fix _ _ _ _ _ _ a b | .hylo _ _ _ a b | .callE _ _ _ _ _ _ _ a b | .mem a b => [a, b]
  | .id a | .alpha a _ | .setOr a _ _ | .succ _ a | .arith _ _ a | .leq _ a _ _ | .lt _ a _ _ | .close _ _ a _ => [a]
  | .call _ _ us _ _ _ a b _ _ _ _ _ => a :: b :: us.map (·.1)
  | _ => []

/-- Each literal in `x`, a generic definition's body's (`Env.gdef`) with the definition's name last; its expansion
    at a use included. -/
def Pre.lits (x : Pre) : List (Pos × OTy × OTy × List (Tup × Tup) × Option String) :=
  x.foldShared fun | .lit p a b ps d => ([(p, a, b, ps, d)], []) | y => ([], y.subs)

/-- Where the variable `k` first occurs in `x`. -/
def Pre.occ (k : Nat) (x : Pre) : Option Pos :=
  (x.foldShared fun | .var p j _ _ _ => (if j == k then [p] else [], []) | y => ([], y.subs)).head?

/-- Whether `x` reads a parameter run on demand (`Form` `some false`), its argument at a call or a definition's
    expansion included. Its `Tm.var k` is no converse of itself (`convTm` takes a variable for a pair test's). -/
def Pre.onDemand (x : Pre) : Bool :=
  !(x.foldShared fun | .var _ _ _ _ (some false) => ([()], []) | y => ([], y.kids)).isEmpty

/-- The variables `x` reads in a form that needs keys (`Form` `some _`): the demand bits a build of `x` starts from. -/
def Pre.demVars (x : Pre) : List Nat :=
  x.foldShared fun | .var _ k _ _ (some _) => ([k], []) | y => ([], y.subs)


/-- The first occurrence of `X`, the variable `k` of `fx` (`μX`, `νX`), where the body is not monotonic in it:
    under an operator that is not, or under an odd number of antitone places, `why` the last of them. -/
partial def Pre.polarity (k : Nat) (fx x : String) (pos : Bool) (why : String) : Pre → Option Err
  | .var p j _ _ _ =>
    if j == k && !pos then
      some ⟨p, s!"{fx}: {x} occurs in {why} at {p.line}:{p.col} (antitone); {x} must occur only in monotonic positions"⟩
    else none
  | y => y.parts.findSome? fun (z, pol) => match pol with
    | .mono => z.polarity k fx x pos why
    | .anti w => z.polarity k fx x (!pos) w
    | .not op => (z.occ k).map fun p => ⟨p,
      s!"{fx}: {x} occurs under {op} at {p.line}:{p.col}; {op} is not monotonic in its argument, so the fixed point need not exist"⟩

def Pre.conjuncts : Pre → List Pre
  | .meet x y => x.conjuncts ++ y.conjuncts
  | x => [x]

/-- The meet of the top-level conjuncts of `x` that do not mention the variable `k`: `X ⊑ φ(X) ⊑ S`, so the
    greatest fixed point lies below `S`, and `ν`'s rounds start there. -/
def Pre.bound (k : Nat) (x : Pre) : Option Pre :=
  match x.conjuncts.filter (·.occ k |>.isNone) with
  | [] => none
  | c :: cs => some (cs.foldl .meet c)

/-- `x` with each variable `.var p k a b t` replaced by `g p k a b t`. A call's parameter bound to a variable of the
    context (`callOf`) is that variable in its `cl` and `od` too, which a walk does not enter: there it takes the form
    of what replaces it, a variable's own, any other argument the body's (closed in `cl`, on demand in `od`). -/
partial def Pre.mapVar (g : Pos → Nat → OTy → OTy → Option Bool → Pre) : Pre → Pre :=
  Pre.rewrite (fun q => q) (fun | .var p k a b t => some (g p k a b t) | _ => none) fun
    | .callE _ _ _ xs₀ .., .callE q c ks xs alt cl od a b =>
      -- the parameters whose variable `g` changed, each with what now stands for it
      let ch : List (Nat × Pre) := ((ks.zip xs₀).zip xs).filterMap fun
        | ((k, .var _ j _ _ t), x) => if j != k then none else match x with
          | .var _ j' _ _ t' => if j' == k && t' == t then none else some (k, x)
          | _ => some (k, x)
        | _ => none
      let tag (f : Option Bool) (y : Pre) : Pre := y.mapVar fun p k a b t => match ch.lookup k with
        | some (Pre.var _ j _ _ t') => .var p k a b (if j == k then t' else f)
        | some _ => .var p k a b f
        | none => .var p k a b t
      if ch.isEmpty then .callE q c ks xs alt cl od a b else .callE q c ks xs alt (tag none cl) (tag (some false) od) a b
    | _, z => z

/-- `x` with each variable of a call's body (`St.args`) the argument it stands for: what `x` computes. -/
def St.expand (st : St) (x : Pre) : Pre := x.mapVar fun p k a b t => (st.args.lookup k).getD (.var p k a b t)

/-! ### Elaboration: environments and the lifted rows of §e -/

/-- An elaborated argument or result: one relation `s ⟶ t`, or a family `i ⟶ a×b` read as its fibres `a ⟶ b`. -/
inductive Arg
  | rel (p : Pre) (s t : OTy)
  | fam (p : Pre) (i a b : OTy)

instance : Inhabited Arg := ⟨.rel default default default⟩

/-- A definition: its arity, and its expansion at given arguments (§e: substituted, lifted when a declared
    parameter is given a family). -/
structure Def where
  arity : Nat
  apply : Pos → List Arg → M Arg
  /-- The declared parameter types, `none` where undeclared; `[]` for a definition that states none (`elabArgs`). -/
  tys : List (Option (OExp × OExp)) := []

structure Env where
  objs : Objs := []
  /-- The parametric objects `obj G(X, …) = o` (`ObjDef.pf`): parameters and body. -/
  pfs : List (String × (List String × OExp)) := []
  defs : List (String × Def) := []
  params : List (String × Arg) := []
  /-- In a body already lifted to an index, a nested `f⟪F⟫` (`Expr.lift`) reads each fibre as its family `F`, and the
      call is lifted with that body, as any call there is (§e). -/
  fibreRel : Bool := false
  /-- The resolver (module design §2.3), and the other programs' definitions and objects by constant: where a name
      the program does not define goes. -/
  res : String → Found := fun _ => .none
  ext : List (Lean.Name × Def) := []
  extObjs : List (Lean.Name × ObjInfo) := []
  /-- The definition generic over objects whose body this is: a numeral literal in it takes its object from the
      context, an object variable the call decides (`litTy`), not from the declared objects. -/
  gdef : Option String := none
  /-- `F` where the term is a fold whose left factor ends at `fix F` (`elabE`'s `.comp`): the fold is `hylo(α°, h)`. -/
  foldOver : Option (PF OTy true) := none
  /-- The program's `dictionary D` statement's name, once one precedes: `<` and `≤` at `sym` order by `rank(D)`. -/
  dict : Option String := none
  /-- The object variables of the definition whose body this is, at this use's objects: a body may name them
      (`x $ φ`), as its parameters' types do. -/
  ovars : List (String × OTy) := []
  /-- The definitions are another program's, read for an importer (`Expand.read`'s homes): their aliases of a number
      object are the use's objects (`seedAliases`). -/
  home : Bool := false

/-- The definition `n`: the program's, else the one the resolver gives. -/
def Env.def? (env : Env) (n : String) : Option Def :=
  (env.defs.lookup n).orElse fun _ => match env.res n with | .ext e => if e.isDef then env.ext.lookup e.const else none | _ => none

/-- The definition whose constant is `c`: another program's (`ext`), else this program's own, whose constant ends in
    its name (`Parse.constOf`), as while the program defining `c` is itself being elaborated. -/
def Env.defOf (env : Env) (c : Lean.Name) : Option Def :=
  (env.ext.lookup c).orElse fun _ => match c with | .str _ n => env.defs.lookup n | _ => none

/-- The infix operator `n`: the program's `_n_`, else the registered infix the resolver gives. -/
def Env.infix? (env : Env) (n : String) : Option Def :=
  (env.defs.lookup s!"_{n}_").orElse fun _ => match env.res n with | .ext e => if e.isInfix then env.ext.lookup e.const else none | _ => none

/-- The object `n`: the program's, else the registered object the resolver gives. -/
def Env.obj? (env : Env) (n : String) : Option ObjInfo :=
  (env.objs.lookup n).orElse fun _ => match env.res n with | .ext e => if e.obj then env.extObjs.lookup e.const else none | _ => none

/-- The parametric object `n`: the program's, else the registered one the resolver gives, kept by its constant
    (`Expand.read`). -/
def Env.pf? (env : Env) (n : String) : Option (List String × OExp) :=
  (env.pfs.lookup n).orElse fun _ => match env.res n with | .ext e => if e.obj then env.pfs.lookup e.const.toString else none | _ => none

/-- The key under which a use binds the declared object `n` of an imported definition to the use's object (`bind`),
    beside its object variables: no variable is spelled so. -/
def objKey (n : String) : String := "@" ++ n

/-- The atom whose number object (`ObjInfo.num`) the object `n` is an alias of (`abbrev I : Obj := Obj.long`). -/
def Env.numAlias? (env : Env) (n : String) : Option QAtomicType :=
  let atom (i : ObjInfo) : Option QAtomicType := if i.num then (match i.obj with | .atom t => some t | _ => none) else none
  (env.obj? n).bind fun i => if i.num then none else match i.ty with | .base b => (env.obj? b).bind atom | _ => none

/-- The object `1` in scope, the source a `nil` no context fixes starts at (`settleNil`). -/
def Env.one (env : Env) : OTy := ((env.obj? "1").map (·.ty)).getD (.base "1")

/-- The positions of `o` not yet given an object by `vs`, each with its source position. -/
partial def OExp.open (xs : List String) (vs : List (String × OTy)) : OExp → List (Pos × String)
  | .var p x => if xs.contains x && (vs.lookup x).isNone then [(p, x)] else []
  | .name .. => []
  | .prod a b | .sum a b | .each _ a b => a.open xs vs ++ b.open xs vs
  | .list a | .set a | .nonEmpty a | .bag a | .fix _ a => a.open xs vs
  | .app _ _ as => as.flatMap (·.open xs vs)

/-- The rows of `F` in sum-of-products form, each as (number of `X` positions, has a payload): a payload is a `const`
    other than the unit `u`. Products distribute over sums, so `(1+A)×X` has the rows of `X + A×X`. -/
def PF.rows (u : OTy) : {b : Bool} → PF OTy b → List (Nat × Bool)
  | _, .one => [(0, false)]
  | _, .const A => [(0, A != u)]
  | _, .X _ => [(1, false)]
  | _, .sum f g _ => f.rows u ++ g.rows u
  | _, .prod f g _ => (f.rows u).flatMap fun (m, p) => (g.rows u).map fun (n, q) => (m + n, p || q)

/-- `o` with each list view replaced by the object it elaborates to (`objOf`): what a composition's middle object and
    an assertion's two sides are compared at (`unifyC`), the cons/snoc view forgotten; `L⁺(A)` is no array. -/
partial def OTy.carrier (isUnit : OTy → Bool) : OTy → OTy
  | .fix F => match F.listView isUnit with
    | some (.nonEmpty, A) => .nonEmpty (A.carrier isUnit)
    | some (_, A) => .arr (A.carrier isUnit)
    | Option.none => .fix F
  | .prod a b => .prod (a.carrier isUnit) (b.carrier isUnit)
  | .sum a b => .sum (a.carrier isUnit) (b.carrier isUnit)
  | .arr a => .arr (a.carrier isUnit)
  | .set a => .set (a.carrier isUnit)
  | o => o

/-- `unify` at the two places a list view is forgotten (design H §2.3): the objects are unified as they are, and
    when that fails, at their carriers (`.fix F` of a list view as `[A]`). -/
def unifyC (p : Pos) (what : String) (x y : OTy) : M Unit := do
  if ← defEq x y then return
  let mc ← Lean.getMCtx
  let u := unitIn (← get).objs
  unify p what ((zonk mc x).carrier u) ((zonk mc y).carrier u)

/-- The one shared object of an integer literal no declared object holds (`litTy`, `settleLit`): unlisted as `at(k)`'s,
    so `objOf` stores it as `.long` and only `ℤ` in a signature names it (`oty`); two defaulted literals compose. -/
def litBase : OTy := .base "ℤ#lit"

mutual
/-- `o` as the program wrote it, resolved: an alias stands for its definition, a variable for its object in `vs`,
    one use's instantiation (§e). -/
partial def oty (env : Env) (vs : List (String × OTy) := []) : OExp → M OTy
  | .name p n => do
    let at_ := (← get).objAt
    match ((vs.lookup (objKey n)).orElse fun _ => env.ovars.lookup (objKey n)).orElse
      (fun _ => if (env.numAlias? n).isSome then at_.lookup (objKey n) else none), env.obj? n with
    | some o, _ => pure o
    | none, some i => pure i.ty
    -- `ℤ` names the base of an integer literal no declared object holds: built in, so `holders` never lists it
    | none, none => if n == "ℤ" then pure litBase else throw ⟨p, s!"unknown object '{n}'"⟩
  | .var p n => match (vs.lookup n).orElse fun _ => env.ovars.lookup n with
    | some o => pure o
    | none => throw ⟨p, s!"the object variable '{n}' is not instantiated here"⟩
  | .prod a b => return .prod (← oty env vs a) (← oty env vs b)
  | .sum a b => return .sum (← oty env vs a) (← oty env vs b)
  | .list a => return .arr (← oty env vs a)
  | .set a => return .set (← oty env vs a)
  | .nonEmpty a => return .nonEmpty (← oty env vs a)
  -- `OTy` has no bag: a bag is written in a `rel_module`, whose rows `RelCompile` reads at `Obj`, not here
  | .bag a => throw ⟨default, s!"Bag({a.show}) has no object in a rel_program; write the program as a rel_module"⟩
  | .each p o a => do
    let ws ← eachWords env vs p o
    let b ← oty env vs a
    pure (Schema.objAt b .prod (ws.map (·, b)))
  | .app p n args => do
    -- `P(A)` is the power object where no program declares its own `P` (`doc/set-type.zh.typ` §10): read only in
    -- object position, so a parameter `P` is untouched
    if let ("P", [a], none) := (n, args, env.pf? n) then return .set (← oty env vs a)
    let some (xs, body) := env.pf? n | throw ⟨p, s!"unknown object '{n}'"⟩
    if args.length != xs.length then throw ⟨p, s!"the object `{n}` takes {xs.length} objects, found {args.length}"⟩
    oty env (xs.zip (← args.mapM (oty env vs))) body
  -- `μ(G(B, …))`: `G` with the objects `B, …` at its first positions, its last position the recursion
  | .fix p o => do
    let (q, n, args) ← match o with
      | .name q n => pure (q, n, [])
      | .app q n args => pure (q, n, args)
      | _ => throw ⟨p, "μ( ) takes a declared parametric object, G or G(B, …)"⟩
    let some (xs, body) := env.pf? n | throw ⟨q, s!"μ({n}): `{n}` is no parametric object (`obj {n}(X) = …`)"⟩
    if args.length + 1 != xs.length then
      throw ⟨q, s!"μ({n}): `{n}` has {xs.length} positions and μ takes the last as the recursion, so it needs {xs.length - 1} objects, found {args.length}"⟩
    match ← pfOfExp env s!"μ({n})" xs ((xs.zip (← args.mapM (oty env vs)))) body with
    | ⟨true, F⟩ =>
      -- LF-6a: a chain (every row at most one `X`) with a payload is a list; only the three views are accepted
      let rs := F.rows env.one
      if rs.all (·.1 ≤ 1) && rs.any (·.2) && (F.listView (· == env.one)).isNone then
        throw ⟨q, "μ(…): a chain with a payload is a list; the accepted forms are 1 + A×X and 1 + X×A (the list [A]) and A + A×X (the non-empty list)"⟩
      pure (match F.listView (· == env.one) with | some (.nonEmpty, A) => .nonEmpty A | _ => .fix F)
    | ⟨false, _⟩ => throw ⟨q, s!"μ({n}): every row of `{n}` has the position, so μ({n}) has no value; `{n}` needs a base row (a constant, 1, or a + with a summand that has no position)"⟩

/-- The body of `obj G(xs) = …` as a `PF`: a position `vs` gives an object is a constant, the `i`-th of the others
    `X i` (`μ(G(B))`'s recursion is `X 0` wherever `G` puts it, as Lean's `Obj.fix` numbers it). A `[ ]` over a position is no `PF` node (it is a composite with `T`, as `hyloPF`'s), so it is refused
    naming the position; `what` is the use that refuses (`fix(G)`). -/
partial def pfOfExp (env : Env) (what : String) (xs : List String) (vs : List (String × OTy)) :
    OExp → M ((b : Bool) × PF OTy b)
  | .var p x => match vs.lookup x with
    | some o => pure ⟨_, .const o⟩
    | none => match (xs.filter fun y => (vs.lookup y).isNone).idxOf? x with
      | some i => pure ⟨_, .X i⟩
      | none => throw ⟨p, s!"`{x}` is no parameter of the declaration"⟩
  | .prod a b => do
    let ⟨_, f⟩ ← pfOfExp env what xs vs a; let ⟨_, g⟩ ← pfOfExp env what xs vs b; pure ⟨_, .prod f g rfl⟩
  | .sum a b => do
    let ⟨_, f⟩ ← pfOfExp env what xs vs a; let ⟨_, g⟩ ← pfOfExp env what xs vs b; pure ⟨_, .sum f g rfl⟩
  | o => match o.open xs vs with
    | (p, x) :: _ => throw ⟨p, s!"{what}: the position {x} is under {match o with | .list _ => "[ ]" | _ => "an object application"}, a composite with the list functor T, which is no PF node; the position must be bare"⟩
    -- the unit is `PF.one`, as Lean's `1 + X` (`.sum .one (.X 0)`, `pfExp`) writes it, never a constant `Obj.one`
    | [] => do
      let a ← oty env vs o
      let objs := (← get).objs
      let one : Bool := match a with
        | .base n => ((objs.lookup n).orElse fun _ => env.obj? n).any (·.obj matches .one) | _ => false
      pure (if one then ⟨_, .one⟩ else ⟨_, .const a⟩)

/-- The words of the elements of the finite object `o` (an object variable's, the call's, at this use): `o` resolved
    and solved to a declared base object, its `ObjInfo.words`. -/
partial def eachWords (env : Env) (vs : List (String × OTy)) (p : Pos) (o : OExp) : M (List String) := do
  let ot ← oty env vs o
  let n ← match zonk (← Lean.getMCtx) ot with
    | .base n => pure n
    | _ => throw ⟨p, s!"`{o.show}` is not determined where ⟨{o.show} ↦ …⟩ is expanded: its elements are read \
        from the object a use gives it; give the use an argument or an expected type at it"⟩
  let some ws := (((← get).objs.lookup n).orElse fun _ => env.obj? n).bind ObjInfo.words
    | throw ⟨p, s!"`{n}` is no finite object of this program: a product over an object needs its elements"⟩
  if ws.isEmpty then throw ⟨p, s!"`{n}` has no element: a product over it has no component"⟩
  pure ws
end

mutual
/-- A solved object's `Obj`: a declared base object as `ObjInfo.obj` stores it (`long` but for `obj F : t`), an
    object variable likewise. -/
partial def objOf (objs : Objs) (dp : Pos) : OTy → Except Err Obj
  | .base n => pure ((objs.lookup n).elim .long (·.obj))
  | .prod a b => return .prod (← objOf objs dp a) (← objOf objs dp b)
  | .sum a b => return .sum (← objOf objs dp a) (← objOf objs dp b)
  | .arr a => return .arr (← objOf objs dp a)
  | .set a => return .set (← objOf objs dp a)
  | .mv _ => throw ⟨dp, "an object is not determined; write the constant's objects, as in ⊤(A,B) or 𝟙(A)"⟩
  -- the unit is the declared object stored as `Obj.one` (`oty` accepted F with `env.one`, a one-element object)
  | .fix F => match F.listView (unitIn objs) with
    | some (.nonEmpty, A) => return .nonEmpty (← objOf objs dp A)
    | some (_, A) => return .arr (← objOf objs dp A)
    | none => return .fix (← pfObjOf objs dp F)
/-- `F` with its constants' objects read by `objOf`. -/
partial def pfObjOf (objs : Objs) (dp : Pos) : {c : Bool} → PF OTy c → Except Err (PF Obj c)
  | _, .one => pure .one
  | _, .X i => pure (.X i)
  | _, .const A => return .const (← objOf objs dp A)
  | _, .sum f g h => return .sum (← pfObjOf objs dp f) (← pfObjOf objs dp g) h
  | _, .prod f g h => return .prod (← pfObjOf objs dp f) (← pfObjOf objs dp g) h
end

/-- `col S "c"`: the term `Schema.col?` gives at `S`'s columns as `Obj`s, typed `S ⟶ C` at the program's objects. -/
def colOf (env : Env) (p : Pos) (s : OExp) (c : String) : Except Err (Res × OTy × OTy) := do
  let (n, i) ← match s with
    | .name _ n => pure (n, env.obj? n)
    | _ => pure (s.show, none)
  let some i := i.filter (!·.cols.isEmpty) | throw ⟨p, s!"`col` reads a column of a schema; `{n}` is no schema"⟩
  let S ← i.cols.mapM fun (k, o) => return (k, ← objOf env.objs p o)
  match Schema.col? S c, i.cols.lookup c with
  | .ok ⟨B, t⟩, some b => pure (⟨_, B, t⟩, i.ty, b)
  | .error m, _ => throw ⟨p, s!"schema `{n}`: {m}"⟩
  | .ok _, none => throw ⟨p, .internal s!"schema `{n}` has the column '{c}' as an `Obj` and not as an object"⟩

/-! ### The lifted rows of §e, each shape stated once -/

/-- The operators a lifted row is written in: at `Pre` a shape builds the row, at `Pat` it recognises one (`keyed`).
    `Pre`'s own constructors are not enough: a `match` pattern cannot repeat an object, and a row's objects repeat.
    `ω`, `π` are what an object and a place are at `τ`. -/
class Shape (τ : Type) where
  ω : Type
  π : Type
  comp : τ → τ → τ
  pair : τ → τ → τ
  meet : τ → τ → τ
  join : τ → τ → τ
  diff : τ → τ → τ
  dom : τ → τ
  id : ω → τ
  outl : ω → ω → τ
  outr : ω → ω → τ
  prod : ω → ω → ω
  top : π → ω → ω → Option τ → τ
  close : π → τ → ω → String → τ

instance : Shape Pre := ⟨OTy, Pos, .comp, .pair, .meet, .join, .diff, .dom, .id, .outl, .outr, .prod, .top, .close⟩

/-- What recognising a row binds, each at its first occurrence: the place `q`, the parts `R`, `S`, the objects
    `a`–`d`. A row that does not mention a hole leaves it unbound. -/
structure Holes where
  q : Option Pos := none
  R : Option Pre := none
  S : Option Pre := none
  a : Option OTy := none
  b : Option OTy := none
  c : Option OTy := none
  d : Option OTy := none

abbrev Pat := StateT Holes Option Unit

/-- A shape as a recogniser. An object a row writes as `a×b` binds `a`, `b` when the term's is a product and is not
    checked otherwise, as a place the row reads its objects from elsewhere. -/
instance : Shape (Pre → Pat) where
  ω := OTy → Pat
  π := Pos → Pat
  comp f g := fun | .comp x y => do f x; g y | _ => failure
  pair f g := fun | .pair x y => do f x; g y | _ => failure
  meet f g := fun | .meet x y => do f x; g y | _ => failure
  join f g := fun | .join x y => do f x; g y | _ => failure
  diff f g := fun | .diff x y => do f x; g y | _ => failure
  dom f := fun | .dom x => f x | _ => failure
  id o := fun | .id x => o x | _ => failure
  outl o o' := fun | .outl x y => do o x; o' y | _ => failure
  outr o o' := fun | .outr x y => do o x; o' y | _ => failure
  prod o o' := fun | .prod x y => do o x; o' y | _ => pure ()
  top q o o' t := fun
    | .top q' x y t' => do q q'; o x; o' y; match t, t' with | none, none => pure () | some f, some z => f z | _, _ => failure
    | _ => failure
  close q f o _ := fun | .close q' x y _ => do q q'; f x; o y | _ => failure

section Shapes

open Shape

variable {τ : Type} [Shape τ]

/-- `RS` lifted, `R : I ⟶ a×b`, `S` keyed: `⟨𝟙,R⟩⟨π₂π₁,⟨π₁,π₂π₂⟩S⟩`, each row `(a,b)` of `R` at its key `i` joined
    with `S` on `(i,b)`. Not `⟨R,S⟩` cut to the agreeing middles, which pairs every row of `R` with every row of `S`
    at a key. -/
def compSh (I a b : ω τ) (R S : τ) : τ :=
  let ab := prod a b
  comp (pair (Shape.id I) R) (pair (comp (outr I ab) (outl a b)) (comp (pair (outl I ab) (comp (outr I ab) (outr a b))) S))

/-- `⟨R,S⟩` lifted: `⟨R,S⟩dom(π₁π₁ ∩ π₂π₁)⟨π₁π₁,⟨π₁π₂,π₂π₂⟩⟩`, pairs of rows of one source. -/
def pairSh (a b c : ω τ) (R S : τ) : τ :=
  let ab := prod a b; let ac := prod a c
  comp (comp (pair R S) (dom (meet (comp (outl ab ac) (outl a b)) (comp (outr ab ac) (outl a c)))))
    (pair (comp (outl ab ac) (outl a b)) (pair (comp (outl ab ac) (outr a b)) (comp (outr ab ac) (outr a c))))

/-- `R×S` lifted: `⟨R,S⟩⟨⟨π₁π₁,π₂π₁⟩,⟨π₁π₂,π₂π₂⟩⟩`. -/
def prodSh (a b a' b' : ω τ) (R S : τ) : τ :=
  let ab := prod a b; let ab' := prod a' b'
  comp (pair R S) (pair (pair (comp (outl ab ab') (outl a b)) (comp (outr ab ab') (outl a' b')))
    (pair (comp (outl ab ab') (outr a b)) (comp (outr ab ab') (outr a' b'))))

/-- A family then a closed `C`: `F⟨π₁,π₂C⟩`, each row's value carried by `C`. -/
def thenSh (a b : ω τ) (F C : τ) : τ := comp F (pair (outl a b) (comp (outr a b) C))

/-- `dom(F)` lifted: `F⟨π₁,π₁⟩`. -/
def domSh (a b : ω τ) (F : τ) : τ := comp F (pair (outl a b) (outl a b))

/-- `⊤` as a family: `D⊤`, `⊤ : I ⟶ a×b`. -/
def topSh (q : π τ) (I a b : ω τ) : τ := top q I (prod a b) none

/-- A closed `C : a ⟶ b` as a family, `D⊤⟨𝟙,C⟩`, `⊤ : I ⟶ a` onto `V`. -/
def constSh (q : π τ) (I a : ω τ) (V : Option τ) (C : τ) : τ := comp (top q I a V) (pair (Shape.id a) C)

/-- `constSh` onto `dom(C')`, `C` read whole there. -/
def closedSh (q : π τ) (I a : ω τ) (C' C : τ) : τ := constSh q I a (some (close q (dom C') a "a closed term in a lifted body")) C

/-- A row `X : I×a ⟶ I×b` keeping each key as a family: `⟨𝟙,⊤⟩⟨π₂,Xπ₂⟩`, `⊤ : I ⟶ a` onto `a`'s universe, as the
    lifted `𝟙` is (`liftConst`). -/
def rowSh (q : π τ) (I a b : ω τ) (X : τ) : τ :=
  comp (pair (Shape.id I) (top q I a none)) (pair (outr I a) (comp X (outr I b)))

end Shapes

/-- A row of §e: its shape at the index `I`, the place `q`, the parts `R S` and the objects `a b c d`, and its keyed
    form from the holes recognising it binds, `K` keying a part at its objects, `a b` the family's. -/
structure LiftRow where
  shape : {τ : Type} → [S : Shape τ] → S.ω → S.π → τ → τ → S.ω → S.ω → S.ω → S.ω → τ
  keyed : (Pre → OTy → OTy → Pre) → OTy → OTy → Holes → Option Pre

/-- The holes `x` binds when it has `r`'s shape. -/
def LiftRow.match? (r : LiftRow) (x : Pre) : Option Holes :=
  (r.shape (τ := Pre → Pat) (fun _ => pure ())
    (fun v => modify fun h => { h with q := h.q <|> some v })
    (fun v => modify fun h => { h with R := h.R <|> some v }) (fun v => modify fun h => { h with S := h.S <|> some v })
    (fun v => modify fun h => { h with a := h.a <|> some v }) (fun v => modify fun h => { h with b := h.b <|> some v })
    (fun v => modify fun h => { h with c := h.c <|> some v }) (fun v => modify fun h => { h with d := h.d <|> some v })
    x).run {} |>.map (·.2)

section Rows

open Pre

variable (I : OTy) (p : Pos)

/-- A closed `C : a ⟶ b` as a family: `D⊤⟨𝟙,C⟩`, `⊤ : I ⟶ a` onto `dom(C)`; `⊤` itself is `D⊤`, `𝟙` is
    `D⊤⟨𝟙,𝟙⟩` (§e). -/
def liftConst (C : Pre) (a b : OTy) : Pre × OTy × OTy :=
  match C with
  | .top _ _ _ none => (topSh p I a b, a, b)
  | .id _ => (constSh p I a none (.id a), a, b)
  | C => (closedSh p I a C C, a, b)

/-- A result as a family over `I`. -/
def famOf : Arg → M (Pre × OTy × OTy)
  | .fam q i a b => do unify p "the index of a family" i I; pure (q, a, b)
  | .rel q s t => pure (liftConst I p q s t)

/-- The rows whose fibre at a source reads only that source, in the order `keyed` tries them. -/
def liftRows : List LiftRow := [
  ⟨fun _ _ R S _ _ _ _ => Shape.join R S, fun K a b h => return join (K (← h.R) a b) (K (← h.S) a b)⟩,
  ⟨fun _ _ R S _ _ _ _ => Shape.meet R S, fun K a b h => return meet (K (← h.R) a b) (K (← h.S) a b)⟩,
  ⟨fun _ _ R S _ _ _ _ => Shape.diff R S, fun K a b h => return diff (K (← h.R) a b) (K (← h.S) a b)⟩,
  -- `D⊤`, `⊤ : I ⟶ a×b`: `D⊤`, `⊤ : I×a ⟶ b`
  ⟨fun I q _ _ a b _ _ => topSh q I a b, fun _ _ _ h => return top (← h.q) (.prod I (← h.a)) (← h.b) none⟩,
  -- a closed `C` onto `V = dom(C')`: `dom(π₂C')π₂C`, so `C'` too runs on the sources in demand, not on its universe
  ⟨fun I q R S a _ _ _ => closedSh q I a R S, fun _ a _ h => return comp (dom (comp (outr I a) (← h.R))) (comp (outr I a) (← h.S))⟩,
  -- a closed `C` onto `V`: `π₂VC`, `C` run on the sources `π₂V` meets
  ⟨fun I q R S a _ _ _ => constSh q I a (some R) S, fun _ a _ h => return comp (comp (outr I a) (← h.R)) (← h.S)⟩,
  ⟨fun I q _ S a _ _ _ => constSh q I a none S, fun _ a _ h => return comp (outr I a) (← h.S)⟩,
  -- `RS` lifted, and `X⦇R⦈` lifted, `G : I×b ⟶ c` keyed: `⟨π₁,Rᴵ⟩G`
  ⟨fun I _ R S a b _ _ => compSh I a b R S, fun K _ _ h => do
    let a ← h.a; return comp (pair (outl I a) (K (← h.R) a (← h.b))) (← h.S)⟩,
  -- `⟨R,S⟩` lifted: `⟨Rᴵ,Sᴵ⟩`
  ⟨fun _ _ R S a b c _ => pairSh a b c R S, fun K _ _ h => do
    let a ← h.a; return pair (K (← h.R) a (← h.b)) (K (← h.S) a (← h.c))⟩,
  -- `R×S` lifted: `⟨⟨π₁,π₂π₁⟩Rᴵ,⟨π₁,π₂π₂⟩Sᴵ⟩` on `I×(a×a')`
  ⟨fun _ _ R S a b a' b' => prodSh a b a' b' R S, fun K _ _ h => do
    let a ← h.a; let a' ← h.c; let s := OTy.prod a a'
    return pair (comp (pair (outl I s) (comp (outr I s) (outl a a'))) (K (← h.R) a (← h.b)))
      (comp (pair (outl I s) (comp (outr I s) (outr a a'))) (K (← h.S) a' (← h.d)))⟩,
  -- `F` then `C`: `FᴵC`
  ⟨fun _ _ F C a b _ _ => thenSh a b F C, fun K _ _ h => return comp (K (← h.R) (← h.a) (← h.b)) (← h.S)⟩,
  -- `dom(F)` lifted: `dom(Fᴵ)π₂`
  ⟨fun _ _ F _ a b _ _ => domSh a b F, fun K _ _ h => do let a ← h.a; return comp (dom (K (← h.R) a (← h.b))) (outr I a)⟩,
  -- a keyed row (`appliedRowL`): `Xπ₂`
  ⟨fun I q X _ a b _ _ => rowSh q I a b X, fun _ _ b h => return comp (← h.R) (outr I b)⟩]

/-- The family `R : I ⟶ a×b` as one relation of the key and the source, `Rᴵ : I×a ⟶ b`, run on the pairs
    (key, source) in demand (§e, cost of the keyed fold). A row whose fibre at a source reads only that source
    is keyed through its parts, so a closed part runs on the sources in demand, not on its domain at every key.
    Any other family is read whole at each key and cut to the source, `⟨π₁R,π₂⟩dom(π₁π₁ ∩ π₂)π₁π₂`: every part
    runs on the keys in demand, so `I` needs no universe (a converse or `ran` here would close over all of `I`). -/
partial def keyed (R : Pre) (a b : OTy) : Pre :=
  ((liftRows I).findSome? fun r => r.match? R >>= r.keyed (keyed · · ·) a b).getD
    (.prim flatRow [R] (.prod I a) b none)

def lComp : Pre × OTy × OTy → Pre × OTy × OTy → M (Pre × OTy × OTy)
  | (R, a, b), (S, b', c) => do
    unifyC p "the middle object of a composition" b' b
    pure (compSh I a b R (keyed I S b c), a, c)

def lThen : Pre × OTy × OTy → Pre × OTy × OTy → M (Pre × OTy × OTy)
  | (F, a, b), (C, s, t) => do
    unifyC p "the middle object of a composition" s b
    if let (.comp keys (.pair src values), .prim row [] _ _ none) := (F, C) then
      if row.sym == elemsRow.sym then
        if let some l := values.lamList? then return (.comp keys (.pair src l), a, t)
    pure (thenSh a b F C, a, t)

def lConv : Pre × OTy × OTy → Pre × OTy × OTy
  | (R, a, b) => (comp R (pair (outr a b) (outl a b)), b, a)

def lRan : Pre × OTy × OTy → Pre × OTy × OTy
  | (R, a, b) => (comp R (pair (outr a b) (outr a b)), b, b)

def lDom : Pre × OTy × OTy → Pre × OTy × OTy
  | (R, a, b) => (comp R (pair (outl a b) (outl a b)), a, a)

/-- `∼R` lifted: `D⊤ − R`, `⊤ : I ⟶ a×b`. -/
def lCompl : Pre × OTy × OTy → Pre × OTy × OTy
  | (R, a, b) => (diff (topSh p I a b) R, a, b)

/-- `∩ ∪ −` lifted: the same operator on the two families. -/
def lSame (op : Pre → Pre → Pre) : Pre × OTy × OTy → Pre × OTy × OTy → M (Pre × OTy × OTy)
  | (R, a, b), (S, a', b') => do
    unify p "the source of the right operand" a' a; unify p "the target of the right operand" b' b
    pure (op R S, a, b)

def lLdiv (R S : Pre × OTy × OTy) : M (Pre × OTy × OTy) := do
  unify p "the source of `\\`'s right operand" S.2.1 R.2.1
  pure (lCompl I p (← lComp I p (lConv R) (lCompl I p S)))

/-- `R/S = (S°\R°)°` lifted, through `lLdiv`, as the unlifted `rdiv` is: one definition of the division. -/
def lRdiv (R S : Pre × OTy × OTy) : M (Pre × OTy × OTy) := do
  unify p "the target of `/`'s right operand" S.2.2 R.2.2
  return lConv (← lLdiv I p (lConv S) (lConv R))

def lPair : Pre × OTy × OTy → Pre × OTy × OTy → M (Pre × OTy × OTy)
  | (R, a, b), (S, a', c) => do
    unify p "the source of the pair's second part" a' a
    pure (pairSh a b c R S, a, .prod b c)

def lProd : Pre × OTy × OTy → Pre × OTy × OTy → Pre × OTy × OTy
  | (R, a, b), (S, a', b') => (prodSh a b a' b' R S, .prod a a', .prod b b')

/-- `[R,S]` lifted: `R⟨π₁inl,π₂⟩ ∪ S⟨π₁inr,π₂⟩`, the row `R(inl×𝟙) ∪ S(inr×𝟙)` with no universe. -/
def lJunc : Pre × OTy × OTy → Pre × OTy × OTy → M (Pre × OTy × OTy)
  | (R, a, c), (S, b, c') => do
    unify p "the target of the case's second part" c' c
    pure (join (comp R (pair (comp (outl a c) (Pre.inl a b)) (outr a c)))
      (comp S (pair (comp (outl b c) (Pre.inr a b)) (outr b c))), .sum a b, c)

/-- `Λ(R)` lifted on the sources `S : I ⟶ a` of each key, `Rπ₁` (`dom`) when none: `⟨𝟙,S⟩⟨π₂,Λ(Rᴵ)⟩`. `Λ` takes
    `S = ⊤` onto `a`'s universe, being total; `E` and `front` take `dom`, as their `a = [x]` has no universe. -/
def lLam (S : Option Pre) : Pre × OTy × OTy → Pre × OTy × OTy
  | (R, a, b) => (comp (pair (id I) (S.getD (comp R (outl a b)))) (pair (outr I a) (lam (keyed I R a b))), a, .arr b)

/-- `X⦇e,S⦈` lifted, `X : I ⟶ a×[x]`, `e : I ⟶ v×v`, `S : I ⟶ (v×x)×v`: `⟨𝟙,X⟩⟨π₂π₁,⟨π₁,π₂π₂⟩⦇e,S'⦈ᴵ⟩`, where
    `⦇e,S'⦈ᴵ : I×[x] ⟶ v` left-folds each array at its key, carrier `I×v`, `S' ≜ ⟨π₁π₁,⟨π₁π₂,π₂⟩⟩⟨π₁,Sᴵ⟩`. -/
def lFold : Pre × OTy × OTy → Pre × OTy × OTy → Pre × OTy × OTy → M (Pre × OTy × OTy)
  | (X, a, xs), (e, v, v'), (S, vx, w) => do
    unify p "the fold's start, a coreflexive" v' v
    let x ← fresh
    unify p "the source of the fold's step" vx (.prod v x)
    unify p "the target of the fold's step" w v
    unify p "the arrays a fold runs on" xs (.arr x)
    let iv := OTy.prod I v; let vx := OTy.prod v x
    let S' := comp (pair (comp (outl iv x) (outl I v)) (pair (comp (outl iv x) (outr I v)) (outr iv x)))
      (pair (outl I vx) (keyed I S vx v))
    pure (compSh I a (.arr x) X (.prim foldIRow [e, S'] (.prod I (.arr x)) v none), a, v)

end Rows

/-- A row that has no lifting (§e). -/
def notLiftable {α : Type} (p : Pos) (what : String) (why := "it runs one relation on every array (§e)") : M α :=
  throw ⟨p, s!"{what} given a family is not liftable: {why}"⟩

/-- The front-end form of a result: a family outside its body is a relation `i ⟶ a×b`. -/
def Arg.plain : Arg → Pre × OTy × OTy
  | .rel q s t => (q, s, t)
  | .fam q i a b => (q, i, .prod a b)

def Arg.isFam : Arg → Bool
  | .fam .. => true
  | _ => false

/-- The row `r` at fresh objects for its constant's object variables: its parameters' types and forms, and its
    type, and the objects of its variables (`Prim.vars` order). -/
def Prim.inst (env : Env) (r : Prim) : M (List ((OTy × OTy) × Option Bool) × OTy × OTy × List OTy) := do
  let vs ← r.vars.mapM fun v => return (v, ← fresh)
  let ps ← r.sig.1.mapM fun ((x, y), f) => return ((← oty env vs x, ← oty env vs y), f)
  pure (ps, ← oty env vs r.sig.2.1, ← oty env vs r.sig.2.2, vs.map (·.2))

/-- The row `o` runs as: `prim s` the row `s`, `inl`, `inr`, `map` theirs (`Prim.written`); none for an operator
    with a term of its own. -/
def Op.row (p : Pos) : Op → M (Option Prim)
  | .prim s => match Prim.find? s with
    | some r => pure (some r)
    | none => throw ⟨p, .internal s!"no row `{s}` in `prims`"⟩
  | .map => pure (some mapRow)
  | _ => pure none

/-- `at(k) : [b] ⟶ b` is its definition `⟨𝟙, ⊤ {k}⟩ at` (`indexRow`): the pair of the array and the constant index `k`,
    `⊤` to the one-row coreflexive `{(k,k)}`. The index object is no declared one (`objOf` stores an unlisted name as
    `.long`, and no program can write this name), so `at(k)` needs no number object in scope. -/
def indexAt (p : Pos) (k : Nat) (b : OTy) : Pre :=
  let n : OTy := .base "at(k)"
  let v := Int64.ofNat k
  .comp (.pair (.id (.arr b)) (.top p (.arr b) n (some (.tm ⟨.long, .long, .val ⟨1, col [v], col [v]⟩⟩))))
    (.prim indexRow [] (.prod (.arr b) n) b none)

/-- Whether every word `ws` reads at `i64`, the atom of `litBase` (`storeAtom`). -/
def litWords (ws : List String) : Bool := ws.all fun w => (wordAt {} "ℤ#lit" .i64 w).toBool

/-- `x` with a `setOr` at its root read as the branch its object chose by `mc`, as `build` runs it. -/
def Pre.pick (mc : Lean.MetavarContext) : Pre → Pre
  | .setOr s x y => if zonk mc s matches .set _ then x else y
  | x => x

/-- `∋ : s ⟶ b` ties `b` to its source once the context fixed it (`doc/set-type.zh.typ` §5): `P(b)` or `[b]` (a list
    view's carrier, `unifyC`); an open `s` waits for a later context, and `settleOpen` reads it `[b]`. -/
def settleMem (p : Pos) (what : String) (s b : OTy) : M Unit := do
  match zonk (← Lean.getMCtx) s with
  | .set x => unify p what x b
  | .mv _ => pure ()
  | _ => unifyC p what s (.arr b)

/-- Propagate known container types through all memberships before defaulting any
    open source. The source of a later membership may be an earlier one's element. -/
def settleMems (p : Pos) (xs : List Pre) (defaults : Bool) : M Unit := do
  let pending := (xs.flatMap Pre.openSrcs).filterMap fun (s, b) => b.map (s, ·)
  let rec propagate (ms : List (OTy × OTy)) (fuel : Nat) : M Unit := do
    let mut openMems := []
    for (s, b) in ms do
      if zonk (← Lean.getMCtx) s matches .mv _ then openMems := (s, b) :: openMems
      else settleMem p "the source of ∋, [A] or P(A)" s b
    if openMems.isEmpty then return
    if openMems.length < ms.length then
      if let n + 1 := fuel then return ← propagate openMems.reverse n
    if defaults then
      for (s, b) in openMems do
        unifyC p "the source of ∋, [A]" s (.arr b)
  propagate pending pending.length

/-- A constant: fresh objects for its type, the explicit ones `(A,B)` unified with source and target; `df` the
    prelude's order test of an order at its object (`cmpTest`). -/
def constant (env : Env) (p : Pos) (o : Op) (objs : List OExp) (rk : Option Pre := none)
    (cmp : OTy → M (Option Pre) := fun _ => pure none) : M Arg := do
  let a ← fresh; let b ← fresh
  -- an order's written object fixes `a` before its test is chosen: the rel_module prelude's `lt` is at pairs only, and
  -- reads an open `a` as no pair (`cmpTest`)
  if o == .lt || o == .leq then for x in objs do unify p s!"the object of {o.sym}" a (← oty env [] x)
  let df ← cmp a
  let row ← match ← o.row p with
    | some r => do
      let (ps, s, t, _) ← r.inst env
      unless ps.isEmpty do throw ⟨p, s!"{r.sym} takes {ps.length} arguments, found 0"⟩
      pure (some (.prim r [] s t none, s, t))
    | none => pure none
  -- `α` is the list's or a `fix F`'s by its target, which the explicit objects may fix: its two objects stay open until
  -- they are unified, then default to the list's (`build` reads the target)
  let (α₁, α₂) ← if o == .alpha then pure (← fresh, ← fresh) else pure (a, b)
  let (q, s, t) : Pre × OTy × OTy := row.getD <| match o with
    | .id => (.id a, a, a)
    | .zero => (.zero a b, a, b)
    | .top => (.top p a b none, a, b)
    | .outl => (.outl a b, .prod a b, a)
    | .outr => (.outr a b, .prod a b, b)
    | .leq => (.leq p a rk df, a, a)
    | .lt => (.lt p a rk df, a, a)
    | .succ => (.succ p a, a, a)
    | .arith k => (.arith p k a, .prod a a, a)
    -- the source stays open until the explicit objects or the context fix it: `[A]`'s or `P(A)`'s (`settleMem`)
    | .mem => (.mem b a, b, a)
    | .inl => (.inl a b, a, .sum a b)
    | .inr => (.inr b a, a, .sum b a)
    | .alpha => (.alpha α₂ (some (.junc (.nil a b) (.prim consRow [] (.prod b (.arr b)) (.arr b) none) a (.prod b (.arr b)))),
        α₁, α₂)
    | .index k => (indexAt p k b, .arr b, b)
    | _ => (.id a, a, a)
  match objs with
  | [] => pure ()
  -- `x $ F` names the one object no other constant takes alone, its target
  | [x] => do
    let tgt := o == .prim "$"
    unify p s!"the {if tgt then "target" else "object"} of {o.sym}" (if tgt then t else s) (← oty env [] x)
  | [x, y] => do unify p s!"the source of {o.sym}" s (← oty env [] x); unify p s!"the target of {o.sym}" t (← oty env [] y)
  | _ => throw ⟨p, s!"{o.sym} takes at most two objects, found {objs.length}"⟩
  if o == .mem then settleMem p "the source of ∋, [A] or P(A)" s a
  if o == .alpha then match zonk (← Lean.getMCtx) t with
    | .fix F => letI : PF.Ob OTy := ⟨env.one, .prod, .sum⟩; unify p "the source of α, F(fix F)" s (F.app fun _ => .fix F)
    | _ => unify p "the source of α, 1 + B×[B]" s (.sum a (.prod b (.arr b))); unify p "the target of α, [B]" t (.arr b)
  pure (.rel q s t)

/-- Whether the declared object `i`, named `n`, holds the word `w`, by its own reader: one of its named elements, a
    number in its range, or (`obj F : t`, `obj N` at `i64`) a word `wordAt` reads at its atom; else why not. -/
def ObjInfo.member (i : ObjInfo) (n w : String) : Except String Unit :=
  if i.elems.contains w then pure () else
  match i.range, i.num, i.obj with
  | some (lo, hi), _, _ => match w.toInt? with
    | some k => if lo ≤ k ∧ k ≤ hi then pure () else throw s!"{w} is not in {n} = {lo}…{hi}"
    | none => throw s!"'{w}' is not an element of {n}"
  | none, true, .atom t => match wordAt {} n t w with | .ok _ => pure () | .error e => throw s!"{e.msg}"
  | _, _, _ => throw s!"'{w}' is not an element of {n}"

/-- The declared objects holding all the words `ws` (`ObjInfo.member`), each once: an imported object is in scope
    under its name and its constant, one object (`Expand.walk`). -/
def holders (objs : Objs) (ws : List String) : List OTy :=
  ((objs.filter fun (n, i) => ws.all fun w => (i.member n w).toBool).map (·.2.ty)).eraseDups

/-- Why no declared object holds all the words `ws`: each object's reader on the first word it refuses. -/
def refusals (objs : Objs) (ws : List String) : String :=
  let rs := objs.foldl (fun (acc : List (OTy × String)) (n, i) => if acc.any (·.1 == i.ty) then acc else
    match (ws.findSome? fun w => match i.member n w with | .error e => some e | .ok _ => none) with
    | some e => acc ++ [(i.ty, e)] | none => acc) []
  s!"no declared object has the elements {ws}" ++ (if rs.isEmpty then "" else s!" ({"; ".intercalate (rs.map (·.2))})")

/-- The atoms the value verbs (`plus`, …) and the orders `≤`, `<` run on (`stepAt`, `ltAt`): `i64`, and every float
    atom, whose verbs are computed on `f64` words (`fval`). -/
def valueAtom (t : QAtomicType) : Bool := intAtoms.contains t || floatAtoms.contains t

/-- The atom the declared object `n` is stored at: its own, or `i64` for an object declared at none (S1). -/
def storeAtom (objs : Objs) (n : String) : QAtomicType :=
  match objs.lookup n with | some { obj := .atom t, ovar := false, .. } => t | _ => .i64

/-- The name and atom of `o`, a number object `op` computes on: a declared object stored at an atom `ok` admits
    (`valueAtom` for the value verbs and orders, `i64` alone for `succ` and `sums`); an object variable whose checks
    are left to each use (`ObjInfo.deferred`) admits every atom. -/
def numObj (objs : Objs) (mc : Lean.MetavarContext) (p : Pos) (o : OTy) (op : String) (ok : QAtomicType → Bool) :
    Except Err (String × QAtomicType) :=
  match zonk mc o with
  | .base n =>
    -- an object declared at no atom is stored at `i64` (S1); at an atom `op` has no step for, `op` is refused, never
    -- run on the bits
    let t := storeAtom objs n
    if ok t || (objs.lookup n).any (·.deferred) then pure (n, t) else
      let ats := ", ".intercalate ((atomNames.filter (ok ·.2)).map (atomName ·.2))
      -- the atoms `op` runs at that `t` casts to without loss (`castOK`): the program casts (`$`), explicitly
      let tos := (atomNames.filter fun a => ok a.2 && t.castOK a.2).map (atomName ·.2)
      let cast := if tos.isEmpty then "" else s!"; cast first, `x $ F` with `F` an object of {", ".intercalate tos}"
      throw ⟨p, s!"{op} on {n}: {n} is an object of {atomName t}, and {op} runs on objects of {ats} only{cast}"⟩
  | .sum a b => throw ⟨p, s!"{op} on {OTy.sum a b}: a nullable `1+N` runs the verbs `nulVerb` names (`plus`, `minus`, `times`, `max`, `min`) only"⟩
  | o => throw ⟨p, s!"{op} runs on a declared object, found {o}"⟩

/-- The object `m` of a sum operand `u+m` of the verb `k`, where `k` runs at `1+i64` (`nulVerb`): `arithOk` and `numObj` then
    check `m`, and `build` that `u` is the unit; none for any other operand, which they check whole. -/
def nulPayload (mc : Lean.MetavarContext) (k : UInt8) (n : OTy) : Option OTy :=
  match zonk mc n with
  | .sum _ m => (nulVerb k).map fun _ => m
  | _ => none

/-- The object the variable `v` of the pattern `e` stands for in `o`, `o` of `e`'s form; none where `e` has no `v`. -/
def OExp.varAt (v : String) : OExp → OTy → Option OTy
  | .var _ n, o => if n == v then some o else none
  | .prod a b, .prod x y | .sum a b, .sum x y => (a.varAt v x).orElse fun _ => b.varAt v y
  | .list a, .arr x | .set a, .set x => a.varAt v x
  | _, _ => none

/-- The atoms the arithmetic verb `k` runs on: the value atoms, `%` (`divide`) on floats only, as it has no integer
    step (`intStep`); `max`, `min` on every ordered atom too, the order picking an operand. -/
def arithOk (k : UInt8) (t : QAtomicType) : Bool :=
  (valueAtom t && (k != Rel.Kernel.Ew.divide || t != .i64)) ||
    (k == Rel.Kernel.Ew.greater || k == Rel.Kernel.Ew.lesser) && t.ordNum.isSome

/-- The factors of a product object, the object itself when it is none. -/
def OTy.factors : OTy → List OTy
  | .prod a b => a.factors ++ b.factors
  | o => [o]

/-- The number objects the node `x` itself computes on, each with its operator and the atoms it admits: `build`
    refuses any other (`numObj`), and `settleLit` settles a literal's open object by them. -/
def Pre.numsAt (mc : Lean.MetavarContext) : Pre → List (OTy × String × (QAtomicType → Bool))
  | .prim r _ s t _ => r.num.flatMap fun (v, ok) =>
    let os := ((r.sig.2.2.varAt v (zonk mc t)).orElse fun _ => r.sig.2.1.varAt v (zonk mc s)).toList
    (if r.pointwise then os.flatMap (zonk mc · |>.factors) else os).map (·, r.sym, ok.contains)
  | .succ _ n => succRow.num.map fun (_, ats) => (n, "succ", ats.contains)
  | .arith _ k n => [((nulPayload mc k n).getD n, (Op.arith k).sym, arithOk k)]
  -- an order at `sym` is the order of the texts (`symOrd`), which `build` gives or refuses for want of the dictionary
  -- at any other object `<` computes on no number object of its own: its definition's nodes carry theirs
  | .leq _ n _ _ => match zonk mc n with | .base _ => [(n, "≤", fun t => t.ordNum.isSome || t == .sym)] | _ => []
  | .lt _ n _ _ => match zonk mc n with | .base _ => [(n, "<", fun t => t.ordNum.isSome || t == .sym)] | _ => []
  -- the ordered prim `build` ranks through `symObj` (`.ranked`): its own atoms, and `sym` by the same rule
  | .ranked (.prim r a s t q) _ => (Pre.prim r a s t q).numsAt mc |>.map fun (n, op, ok) => (n, op, fun t => ok t || t == .sym)
  | _ => []

/-- `numsAt` of `x` and of its parts, a definition's body at its use included; a `.ranked` prim is read once, by
    `numsAt` of the `.ranked`, not again by its own atoms. -/
def Pre.nums (mc : Lean.MetavarContext) (x : Pre) : List (OTy × String × (QAtomicType → Bool)) :=
  x.foldShared fun y => (y.numsAt mc, match y with
    | .ranked (.prim r a s t q) _ => (Pre.prim r a s t q).subs ++ y.subs.drop 1
    | _ => y.subs)

/-- Why the rows `ts` of a literal's position do not determine its object: they are none (an empty array's
    elements), or several declared objects hold their words. -/
def litOpen (objs : Objs) (p : Pos) (ts : List Tup) : Err :=
  let ws := ts.filterMap fun | .leaf w => some w | _ => none
  if ts.isEmpty then ⟨p, s!"the object of {(Tup.arr []).show} cannot be read off an empty array: write nil(A,[O])"⟩
  else ⟨p, s!"the elements {ws} are in {holders objs ws}; write the literal after its object"⟩

/-- The object of a literal's position, `ts` the sides there, one per row or array element (§c): a word's is the
    one declared object holding all the words, a pair's the product of its parts', an array's `[O]`, `O` the
    object of the elements of all its arrays together. Where the rows do not determine it (`litOpen`) it is an
    open object, which the context fixes as it fixes `nil`'s; `litCol` reports one still open at `build`. In the
    body of a generic definition `gd` numerals are open first: their object may be an object variable, which each
    call puts an object at, so the declared objects decide only what the context leaves open (`settleOpen`). -/
partial def litTy (objs : Objs) (gd : Option String) (p : Pos) (ts : List Tup) : M OTy := do
  let t := ts.headD default
  if let some r := ts.find? (!·.like t) then
    throw ⟨p, s!"the rows of a literal nest alike: found {r.show}, expected the form of {t.show}"⟩
  match ts, t with
  | [], _ => fresh
  | _, .leaf _ =>
    let ws := ts.filterMap fun | .leaf w => some w | _ => none
    if gd.isSome && ws.all (numParts · |>.isSome) then fresh else
    match holders objs ws with
    | [o] => pure o
    | [] => if litWords ws then pure litBase else throw ⟨p, refusals objs ws⟩
    | _ => fresh
  | _, .pair .. =>
    pure (.prod (← litTy objs gd p (ts.map fun | .pair a _ => a | r => r))
      (← litTy objs gd p (ts.map fun | .pair _ b => b | r => r)))
  -- one-character strings only: a `char` or a text, which the context decides (`Tup.char?`, `settleLit`)
  | _, .arr _ => if ts.all (·.char?.isSome) then fresh else
    pure (.arr (← litTy objs gd p (ts.flatMap fun | .arr es => es | _ => [])))
  | _, .set _ => pure (.set (← litTy objs gd p (ts.flatMap fun | .set es => es | _ => [])))

/-- The object `o` of a literal's position `ts` that the context left open: of the declared objects holding its
    words (`litTy`'s rule), the one every number verb `ns` at `o` runs on (`Pre.nums`, `numObj`): `{(2024.01.15,1)}`
    beside `length`'s count is `D ⟶ N`, though a date object also holds `1`. Still open where several are left;
    an error where its words are held by none, or by none the verbs run on. -/
partial def settleLit (objs : Objs) (ns : List (OTy × String × (QAtomicType → Bool))) (p : Pos) (d : Option String)
    (ts : List Tup) (o : OTy) : M Unit := do
  let mc ← Lean.getMCtx
  match zonk mc o, ts with
  | _, [] => pure ()
  | .mv m, .leaf _ :: _ =>
    let ws := ts.filterMap fun | .leaf w => some w | _ => none
    let vs := ns.filter fun (n, _) => zonk mc n == .mv m
    let hs := holders objs ws
    match hs.filter fun h => vs.all fun (_, op, ok) => (numObj objs mc p h op ok).toBool with
    | [h] => unify p "the literal's object" o h
    | [] =>
      if hs.isEmpty && litWords ws && vs.all fun (_, op, ok) => (numObj objs mc p litBase op ok).toBool then
        return ← unify p "the literal's object" o litBase
      let who := match d with | some d => s!"`{d}`: " | none => ""
      if hs.isEmpty then throw ⟨p, s!"{who}{refusals objs ws}, and no object variable is put at them"⟩
      throw ⟨p, s!"{who}the elements {ws} are in {hs}, and {", ".intercalate (vs.map (·.2.1)).eraseDups} runs on none of them"⟩
    | _ => pure ()
  | .prod x y, .pair .. :: _ => do
    settleLit objs ns p d (ts.map fun | .pair a _ => a | r => r) x
    settleLit objs ns p d (ts.map fun | .pair _ b => b | r => r) y
  | .arr x, .arr _ :: _ => settleLit objs ns p d (ts.flatMap fun | .arr es => es | _ => []) x
  | .set x, .set _ :: _ => settleLit objs ns p d (ts.flatMap fun | .set es => es | _ => []) x
  -- one-character strings no context read as `char`s (`litTy`): texts, as every other string
  | .mv _, .arr _ :: _ => do
    unify p "the literal's object" o (.arr (← litTy objs d p (ts.flatMap fun | .arr es => es | _ => [])))
    settleLit objs ns p d ts o
  | .mv _, .set _ :: _ => do
    unify p "the literal's object" o (.set (← litTy objs d p (ts.flatMap fun | .set es => es | _ => [])))
    settleLit objs ns p d ts o
  | _, _ => pure ()

/-- What no context fixed once the terms `xs`, which share their objects (a check's two sides), are elaborated: a
    `nil`'s source starts at `1`, B&dM's `nil : 1 ⟶ [A]`, `Env.one` (§e); `∋`'s is the array's `[b]` where no context
    made it `P(b)` (`settleMem`), before the literals, which it may fix; a literal's open object is settled by its
    words and the number verbs at it (`settleLit`). `keep`: the variables a theorem's statement type names, where an
    open `nil` source stays a variable (`theoremChecks`): the law at every source, which includes `1`; an inner one
    (`⊤ nil`'s) still starts at `1`, since `⊤` onto any object fails at an empty one. -/
def settleOpen (env : Env) (p : Pos) (xs : List Pre) (keep : M (List Lean.MVarId) := pure []) : M Unit := do
  settleMems p xs true
  let ks ← keep
  xs.forM fun x => do
    x.openSrcs.forM fun (a, b?) => do
      if let (.mv m, none) := (zonk (← Lean.getMCtx) a, b?) then unless ks.contains m do unify p "nil's source" a env.one
  let ns := xs.flatMap (·.nums (← Lean.getMCtx))
  xs.forM fun x => x.lits.forM fun (q, a, b, ps, d) => do
    settleLit env.objs ns q d (ps.map (·.1)) a; settleLit env.objs ns q d (ps.map (·.2)) b

/-- The argument `q : s ⟶ _` of row `r` in the form `f` its parameter takes it: a pair test is tested on the pairs
    the row compares (`build`, `param`), not read whole. -/
def Prim.pass (r : Prim) (p : Pos) (f : Option Bool) (q : Pre) (s : OTy) : Pre := match f with
  | some true => .close p q s s!"{r.sym}( )"
  | some false => q
  | none => .close p q s s!"{r.sym}( ) reads its argument whole"

/-- A row applied to relations: each unified with its parameter's type and passed in its form (`Form`): a pair
    test, run on demand, or read whole. -/
def appliedRow (env : Env) (p : Pos) (r : Prim) (qs : List (Pre × OTy × OTy)) : M Arg := do
  let (ps, s, t, _) ← r.inst env
  unless ps.length == qs.length do throw ⟨p, s!"{r.sym}: wrong number of arguments, found {qs.length}"⟩
  let xs ← (ps.zip qs).mapM fun (((x, y), f), (q, s', t')) => do
    unify p s!"the source of {r.sym}'s argument" s' x; unify p s!"the target of {r.sym}'s argument" t' y
    pure (r.pass p f q s')
  pure (.rel (.prim r xs s t none) s t)

/-- Collect the values of each relation in a family on the full source universe. -/
def powerL (I : OTy) (p : Pos) (q : Pre) (s t : OTy) : Arg :=
  let (r, a, b) := lLam I (some (.top p I s none)) (q, s, t)
  .fam r I a b

/-- `Λ(R)` collects the finite image as a set. In a family only the value
    component is collected, and the key is carried through. -/
def singletonImage (p : Pos) : Arg → Arg
  | .rel q s t => .rel (.comp (.lam q) (.setify t)) s (.set t)
  | .fam q I s t =>
    let r := keyed I q s t
    .fam (.comp (.pair (.id I) (.top p I s none)) (.pair (.outr I s) (.comp (.lam r) (.setify t)))) I s (.set t)

/-- A builtin applied to relations, every argument one relation. -/
def applied (env : Env) (p : Pos) (o : Op) (as : List (Pre × OTy × OTy)) : M Arg := do
  if let some r ← o.row p then return ← appliedRow env p r as
  match as with
  | [(q, s, t)] => do
    match o with
    | .lam => pure (singletonImage p (.rel q s t))
    | .E => pure (singletonImage p (.rel (.comp (.mem (.set s) s) q) (.set s) t))
    | _ => throw ⟨p, s!"{o.sym} takes {(Op.table.find? (·.2.1 == o)).map (·.2.2) |>.getD 0} arguments, found 1"⟩
  | as => throw ⟨p, s!"{o.sym}: wrong number of arguments, found {as.length}"⟩

/-- A row given families over `I`: each argument `R : I ⟶ a×b` keyed, `⟨π₁,Rᴵ⟩ : I×a ⟶ I×b`, the row run once on
    them at `I×v` for each object variable `v`, and its result a family again (`rowSh`): what the row means at each
    key exactly when its meaning commutes with keying, `Prim.KeyLifts`, which `Prim.keyLifts_ok` proves of every
    row with `keyLift`; any other row has no lifting. `Prim.inst` makes its object variables fresh (`{}`). -/
def appliedRowL (I : OTy) (p : Pos) (r : Prim) (as : List Arg) : M Arg := do
  -- `ran`, `dom` lifted are compositions of the family's own pairs (`lRan`, `lDom`), which need no `KeyLifts`
  if let ([x], some l) := (as, [(ranRow.sym, lRan), (domRow.sym, lDom)].lookup r.sym) then
    let q := l (← famOf I p x); return .fam q.1 I q.2.1 q.2.2
  unless r.keyLift do
    notLiftable p s!"{r.sym}( )" "no theorem proves its meaning commutes with keying (`Prim.KeyLifts`, `keyLift`)"
  let ks := (← as.mapM (famOf I p)).map fun (R, a, b) => (Pre.pair (.outl I a) (keyed I R a b), OTy.prod I a, OTy.prod I b)
  let (q, s, t) := (← appliedRow {} p r ks).plain
  let a ← fresh; let b ← fresh
  unify p s!"the source of {r.sym} at the keys" s (.prod I a); unify p s!"the target of {r.sym} at the keys" t (.prod I b)
  pure (.fam (rowSh p I a b q) I a b)

/-- A builtin applied with a family among its arguments, by the rows of §e; a row by `appliedRowL`. -/
def appliedL (I : OTy) (p : Pos) (o : Op) (as : List Arg) : M Arg := do
  if let some x ← o.row p then return ← appliedRowL I p x as
  let fs ← as.mapM (famOf I p)
  if let (.lam, [(q, s, t)]) := (o, fs) then return singletonImage p (.fam q I s t)
  let r ← match o, fs with
    | .E, [R] => do
      let b := R.2.1
      let (v, a, t) ← lComp I p (liftConst I p (.mem (.set b) b) (.set b) b) R
      pure (.comp (.pair (.id I) (.comp v (.outl a t))) (.pair (.outr I a) (.comp (.lam (keyed I v a t)) (.setify t))), a, .set t)
    | o, _ => notLiftable p s!"{o.sym}( )"
  pure (.fam r.1 I r.2.1 r.2.2)

/-- The injection `o` (`inl` or `inr`) composed with the algebra `x` of a fold. -/
def foldInj (env : Env) (m : Option OTy) (p : Pos) (x : Arg) (o : Op) : M Arg := do
  let i ← constant env p o []
  match m, x with
  | some I, .fam .. => let q ← lComp I p (← famOf I p i) (← famOf I p x); pure (.fam q.1 I q.2.1 q.2.2)
  | _, _ =>
    let (q, s, t) := i.plain; let (q', s', t') := x.plain
    unify p "the source of ⦇R⦈'s algebra R, 1 + E×V" s' t; pure (.rel (.comp q q') s t')

/-- `⦇R⦈`, `R : 1 + E×V ⟶ V`, as the kernel's start `ran(inl R)` and step `inr R`, given `R` elaborated (`.inr`) or
    `R` written `[a,S]` with `a`, `S` elaborated (`.inl`): then `ran(a)` and `S` by `inl[a,S] = a`, `inr[a,S] = S`, so
    no injection runs. The parts come elaborated because `elabE` recurses only on subterms. -/
def foldParts (env : Env) (m : Option OTy) (p : Pos) : (Arg × Arg) ⊕ Arg → M (Arg × Arg)
  | .inl (a, s) => base a s
  | .inr x => do base (← foldInj env m p x .inl) (← foldInj env m p x .inr)
where
  base (a s : Arg) : M (Arg × Arg) := do
    let (src, tgt) := match a with | .rel _ s t | .fam _ _ s t => (s, t)
    unify p "the target of ⦇R⦈'s base inl R, the target of its step inr R" tgt (match s with | .rel _ _ t | .fam _ _ _ t => t)
    -- a base `a : B ⟶ V` means the book's `⊤a`, `⊤ : 1 ⟶ B`, as `ran(⊤a) = ran(a)` is the kernel's start
    -- either way; so `1` is its source only where nothing else fixed one, as `settleNil` does for `nil`: a base on
    -- one object, a coreflexive on `V` (`sum`'s `0`), is its own start
    let mc ← Lean.getMCtx
    match zonk mc src, zonk mc tgt with
    | .mv i, .mv j => if i != j then unify p "the source of ⦇R⦈'s base inl R" src env.one
    | .mv _, _ => unify p "the source of ⦇R⦈'s base inl R" src env.one
    | _, _ => pure ()
    -- `ran(a)` is the prelude's definition, found by its row's constant, so a program that renames it still folds; a
    -- family `a` takes `lRan`, as the definition's `𝟙` lifted would need `V`'s universe; with no prelude in scope (a
    -- `rel_module`, whose `ran` is the row) the row itself
    match m, a, ranRow.prelude.bind env.defOf with
    | some I, .fam .., _ => do let r := lRan (← famOf I p a); pure (.fam r.1 I r.2.1 r.2.2, s)
    | _, _, some d => pure (← d.apply p [a], s)
    | _, _, none => pure (← appliedRow env p ranRow [a.plain], s)

/-- A binary operator on one relation each side. -/
def binary (p : Pos) (o : Bin) : Pre × OTy × OTy → Pre × OTy × OTy → M Arg
  | (q, s, t), (r, s', t') => do
    match o with
    | .meet | .join | .diff => do
      unify p s!"the source of {o.sym}'s right operand" s' s; unify p s!"the target of {o.sym}'s right operand" t' t
      let x := match o with
        | .meet => Pre.meet q r | .join => .join q r | _ => .diff q r
      pure (.rel x s t)
    | .rdiv => do
      unify p "the target of `/`'s right operand" t' t
      pure (.rel (Pre.rdivWhole p q r s s') s s')
    -- `R÷∋` on `[A]` is `Λ(R)` with sets as sorted arrays (`lamDen_symDiv`); a `∋` whose source is still open waits
    -- for the whole term (`Pre.setOr`), so the choice does not depend on how a chain is grouped
    | .symDiv => do
      unify p "the target of `÷`'s right operand" t' t
      let whole := Pre.symDiv p q r s s'
      match r, zonk (← Lean.getMCtx) s' with
      | .mem _ _, .set _ => pure (.rel whole s s')
      | .mem _ _, .mv _ => pure (.rel (.setOr s' whole (.lam q)) s s')
      | .mem _ b, _ => do unify p "the source of ∋ in R÷∋, [A]" s' (.arr b); pure (.rel (.lam q) s s')
      | _, _ => pure (.rel whole s s')
    | .ldiv => do
      unify p "the source of `\\`'s right operand" s' s
      let w := "R\\S reads its operands whole outside a meet with a term run on demand"
      pure (.rel (.ldiv p (.close p q s w) (.close p r s w) t t') t t')
    -- `R×S = ⟨π₁R,π₂S⟩`: `build` runs it as that pair when an operand runs on demand
    | .prod => pure (.rel (.prod (.close p q s "R×S") (.close p r s' "R×S")) (.prod s s') (.prod t t'))

/-- A binary operator with a family on a side, by the rows of §e. -/
def binaryL (I : OTy) (p : Pos) (o : Bin) (x y : Arg) : M Arg := do
  let whole : M (Pre × OTy × OTy) := do
    let R ← famOf I p x; let S ← famOf I p y
    match o with
    | .meet => lSame p Pre.meet R S
    | .join => lSame p Pre.join R S
    | .diff => lSame p Pre.diff R S
    | .rdiv => lRdiv I p R S
    -- `R/S ∩ (S/R)°` lifted part by part, as `Pre.symDiv` is outside a family
    | .symDiv => lSame p Pre.meet (← lRdiv I p R S) (lConv (← lRdiv I p S R))
    | .ldiv => lLdiv I p R S
    | .prod => pure (lProd R S)
  -- `R÷∋` on `[A]` is `Λ(R)` (`powerL`); an open source of `∋` waits for the whole term, as in `binary`
  if let (.symDiv, .fam q _ s t, .rel (.mem s' b) _ t') := (o, x, y) then
    let src := zonk (← Lean.getMCtx) s'
    if !(src matches .set _) then
      unify p "the target of `÷`'s right operand" t' t
      let L := powerL I p q s t
      if src matches .mv _ then
        if let .fam l .. := L then
          let r ← whole; return .fam (.setOr s' r.1 l) I r.2.1 r.2.2
      unify p "the source of ∋ in R÷∋, [A]" s' (.arr b)
      return L
  let r ← whole
  pure (.fam r.1 I r.2.1 r.2.2)

/-- A defined operator's result where it is used, given the arguments `as`: a family stays one inside a lifted
    body of the same index when an argument is a family of that body; applied to closed terms only, it is a
    closed relation `i ⟶ a×b`, which enters the body by the closed row (§e, mixed terms), as it does outside. -/
def settle (m : Option OTy) (p : Pos) (as : List Arg) : Arg → M Arg
  | .fam q i a b => match m, as.any Arg.isFam with
    | some I, true => do unify p "the index of a family" i I; pure (.fam q i a b)
    | _, _ => pure (.rel q i (.prod a b))
  | r => pure r

/-- The prelude's order test of the strictness of `o` (`cmpOps` names it) at `a×a ⟶ a×a`, as `rk` reads `rank`; none
    when it is not in scope (the prelude's lines above it), and for an operator that is no order. -/
def cmpTest (env : Env) (p : Pos) (o : Op) (a : OTy) : M (Option Pre) := do
  let strict := o == .lt
  let some (n, _) := (if o == .lt || o == .leq then cmpOps.find? (·.2 == strict) else none) | return none
  -- by the row's constant in any prelude (`preludeRoots`), else the prelude's own while it is elaborated (`Env.defOf`)
  let some d := (preludeRoots.findSome? (env.ext.lookup <| ·.str n)).orElse fun _ => env.defs.lookup n | return none
  let (st, ms) := (← get, ← Lean.Meta.saveState)
  let (q, s, t) := (← settle none p [] (← d.apply p [])).plain
  -- a test on pairs of pairs (the `rel_module` prelude's `lt`, `Prod.Lex`) is no order at an object that is no pair:
  -- there the order stays open; `unify` would only record the clash
  if let .prod (.prod ..) _ := zonk (← Lean.getMCtx) s then
    unless zonk (← Lean.getMCtx) a matches .prod .. do set st; ms.restore; return none
  unify p s!"the source of the order test `{n}`" s (.prod a a); unify p s!"the target of the order test `{n}`" t (.prod a a)
  pure (some q)

def preAlg : PF.Alg OTy fun _ _ => Pre where
  id := .id
  comp := .comp
  outl := .outl
  outr := .outr
  pair := .pair
  inl := .inl
  inr := .inr
  conv := .conv
  join := .join

/-- A `PF` with its index, as `hyloPF` builds it: the index is computed from the nodes, not known beforehand. -/
abbrev PFS (O : Type) := (b : Bool) × PF O b

def PFS.sum (x y : PFS O) : PFS O := ⟨_, .sum x.2 y.2 rfl⟩
def PFS.prod (x y : PFS O) : PFS O := ⟨_, .prod x.2 y.2 rfl⟩

mutual
/-- `hylo(c, S)`'s functor `G`, read off `c : a ⟶ t` (`t = G(a)`) and `S : s ⟶ b` (`s = G(b)`) along `×`, `+`, `[ ]`,
    as a `PF` with its one position: a place where `t` is `a` and `s` is `b` (or not known yet) is the position `X`,
    one where they are one object a constant. A `[ ]` is no `PF` node: its element's `hyloG` is `mapRow`, and that
    term is the position `X` stands for, at the objects `arr t₁ ⟶ arr u₁`. The position's term and objects, none
    where `G` is constant; two places with other objects need two positions (P3, architecture §8.1 item 1). -/
partial def hyloPF (p : Pos) (k : Nat) (a b : OTy) (t s : OTy) : M (PFS OTy × Option (Pre × OTy × OTy)) := do
  let any := match s with | .mv _ => true | _ => false
  if t == a && (s == b || any) then return (⟨_, .X 0⟩, some (.var p k a b none, a, b))
  -- both parts' positions are one position: the same objects, whichever term stands for it
  let two (mk : PFS OTy → PFS OTy → PFS OTy) (x y : PFS OTy × Option (Pre × OTy × OTy)) :
      M (PFS OTy × Option (Pre × OTy × OTy)) := match x.2, y.2 with
    | none, none => pure (⟨_, .const t⟩, none)
    | some r, none | none, some r => pure (mk x.1 y.1, some r)
    | some r, some r' =>
      if r.2 == r'.2 then pure (mk x.1 y.1, some r)
      else throw ⟨p, s!"hylo(c, S): G reads X at {r.2.1} ⟶ {r.2.2} and at {r'.2.1} ⟶ {r'.2.2}; one position only"⟩
  match t, s with
  | .prod t₁ t₂, .prod s₁ _s₂ | .prod t₁ t₂, s₁@(.mv _) =>
    let s₂ := match s with | .prod _ s₂ => s₂ | _ => s₁
    two PFS.prod (← hyloPF p k a b t₁ s₁) (← hyloPF p k a b t₂ s₂)
  | .sum t₁ t₂, .sum s₁ _s₂ | .sum t₁ t₂, s₁@(.mv _) =>
    let s₂ := match s with | .sum _ s₂ => s₂ | _ => s₁
    two PFS.sum (← hyloPF p k a b t₁ s₁) (← hyloPF p k a b t₂ s₂)
  | .arr t₁, .arr s₁ | .arr t₁, s₁@(.mv _) =>
    let (g₁, u₁, m₁) ← hyloG p k a b t₁ s₁
    if !m₁ then return (⟨_, .const t⟩, none)
    return (⟨_, .X 0⟩, some (.prim mapRow [g₁] (.arr t₁) (.arr u₁) none, .arr t₁, .arr u₁))
  | _, _ =>
    if t == s || any then return (⟨_, .const t⟩, none)
    throw ⟨p, s!"hylo(c, S): c's target and S's source differ at {t} against {s}, which is neither {a} against {b} \
      (the recursion) nor one object (a constant); G is read off them"⟩

/-- `hylo(c, S)`'s functor `G` as terms (`hyloPF`): `G(X) : t ⟶ G(b)`, `X` the variable `k`, the object `G(b)`, and
    whether `G` reads `X` there (`false` where `G` is constant, `𝟙`); the terms `μX : c G(X) S` would elaborate to as
    written. `G`'s membership is `Tm.kids` of them. -/
partial def hyloG (p : Pos) (k : Nat) (a b : OTy) (t s : OTy) : M (Pre × OTy × Bool) := do
  match ← hyloPF p k a b t s with
  | (_, none) => return (.id t, t, false)
  | (G, some (R, A, B)) => return (PF.map preAlg G.2 (σ := fun _ => A) (τ := fun _ => B) (fun _ => R), G.2.app fun _ => B, true)
end

/-- `G(R, …)`, the relator of `obj G(xs) = body`: `PF.map` of its `PF` at the relations, one per position, so `G(B, …)`
    (`oty`) is its source and target objects with the relations' sources and targets there. -/
def pfRelator (env : Env) (n : String) (xs : List String) (body : OExp) (p : Pos) (as : List Arg) : M Arg := do
  let rs ← as.mapM fun | .rel q s t => pure (q, s, t) | _ => throw ⟨p, s!"`{n}` takes relations"⟩
  let ⟨_, F⟩ ← pfOfExp env s!"{n}(R)" xs [] body
  -- every position is below `xs.length = rs.length` (the arity of the definition), so the default is never read
  let σ i := (rs.getD i default).2.1
  let τ i := (rs.getD i default).2.2
  let q : Pre := PF.map preAlg F (σ := σ) (τ := τ) fun i => (rs.getD i default).1
  let _ : PF.Ob OTy := ⟨env.one, .prod, .sum⟩
  pure (.rel q (F.app σ) (F.app τ))

/-- `⦇h⦈` on a `fix F` (the left factor's target), the book's `hylo(α°, h)`, `h : F(B) ⟶ B`: `F` read off
    `α° : fix F ⟶ F(fix F)` and `h`'s source by `hyloG`, as `hylo( )`'s is, so `h` unifies with `F` at the fold's
    target. A fold on any other source stays the array's fold (`elabE`), so `⦇0,+⦈` infers its element as before. -/
def hyloFold (env : Env) (p : Pos) (F : PF OTy true) (h : Arg) : M Arg := inScope do
  let (qh, s', b) := h.plain
  let a : OTy := .fix F
  let k ← modifyGet fun st => (st.fixes, { st with fixes := st.fixes + 1 })
  let _ : PF.Ob OTy := ⟨env.one, .prod, .sum⟩
  let t := F.app fun _ => a
  let mc ← Lean.getMCtx
  let (gx, gb, _) ← hyloG p k a (zonk mc b) (zonk mc t) (zonk mc s')
  unify p "the source of the fold's algebra h, F(B)" s' gb
  pure (.rel (.hylo p k (.comp (.comp (.conv (.alpha a none)) gx) qh) a b) a b)

/-- The `F` where a fold's left factor `x` ends at `fix F`, outside the family mode (`hyloFold`); none elsewhere. -/
def fixSource (m : Option OTy) (x : Arg) : M (Option (PF OTy true)) := do
  match m, x with
  | none, .rel _ _ t => match zonk (← Lean.getMCtx) t with | .fix F => pure (some F) | _ => pure none
  | _, _ => pure none

/-- The `F` of the declared source `fix F` of a definition whose body `e` is a fold, or a composition whose first factor
    is one (`⦇h⦈ ≫ S`): that fold reads its source there, as after a left factor ending at `fix F` (`fixSource`); `vs`
    are the declared type's object variables. -/
def declaredSource (env : Env) (vs : List (String × OTy)) (e : Expr) (ty : Option (OExp × OExp)) :
    M (Option (PF OTy true)) := do
  match e, ty with
  | .comp a _, ty => declaredSource env vs a ty
  | .fold .., some ty => match zonk (← Lean.getMCtx) (← oty env vs ty.1) with | .fix F => pure (some F) | _ => pure none
  | _, _ => pure none

/-- The body `body` of `c` elaborated once, each name of `bs` in it a variable of its own (`St.fixes`), applied to
    the argument `bs` gives it (`Pre.callE`), so each argument is computed once however often the body reads it. An
    argument or a body that is a family is the expansion (`bs` put in place), which §e lifts by its shape. The
    variables are `inScope`: numbered by the binders around the call, so each use of `c` binds the same ones. -/
def callOf (env : Env) (p : Pos) (c : String) (bs : List (String × Arg)) (body : Env → M Arg) : M Arg := inScope do
  let rels := bs.filterMap fun | (n, .rel q s t) => some (n, q, s, t) | _ => none
  -- a variable is bound to itself, read in its own form: copying it recomputes nothing
  let own : Pre → Option Nat := fun | .var _ k _ _ _ => some k | _ => none
  if bs.isEmpty || rels.length != bs.length || rels.all (own ·.2.1 |>.isSome) then
    return ← body { env with params := bs }
  let ks ← rels.mapM fun (_, q, _) => match own q with
    | some k => pure k
    | none => modifyGet fun s => (s.fixes, { s with fixes := s.fixes + 1 })
  let σ := (ks.zip (rels.map (·.2.1))).filter fun (_, q) => (own q).isNone
  modify fun st => { st with args := st.args ++ σ.map fun (k, q) => (k, st.expand q) }
  let r ← body { env with params := (rels.zip ks).map fun ((n, q, s, t), k) =>
    (n, if (own q).isSome then .rel q s t else .rel (.var p k s t none) s t) }
  let alt (q : Pre) := q.mapVar fun p' k a b t => (σ.lookup k).getD (.var p' k a b t)
  let form (q : Pre) (f : Option Bool) :=
    q.mapVar fun p' k a b t => .var p' k a b (if (σ.lookup k).isSome then f else t)
  pure <| match r with
    | .rel q s t => .rel (.callE p c ks (rels.map (·.2.1)) (alt q) (form q none) (form q (some false)) s t) s t
    | .fam q i s t => .fam (alt q) i s t

/-- A table at `p`, its objects read from its words and unified with the declared type `ty` where there is one. With
    `callee`, `ty` is a called definition's parameter type: a position it fixes (no object variable) is that object,
    read by no `litTy`, one it leaves open is read off the words as an undeclared table's. -/
def litArg (env : Env) (p : Pos) (ps : List (Tup × Tup)) (ty : Option (OExp × OExp)) (callee := false) : M Arg := do
  let pos (o : Option OExp) (ts : List Tup) : M OTy := match o with
    | some O => if !callee || O.vars.isEmpty then oty env [] O else litTy env.objs env.gdef p ts
    | none => litTy env.objs env.gdef p ts
  let a ← pos (ty.map (·.1)) (ps.map (·.1)); let b ← pos (ty.map (·.2)) (ps.map (·.2))
  if let some (A, B) := ty then
    if !callee || A.vars.isEmpty then unify p "the table's source" a (← oty env [] A)
    if !callee || B.vars.isEmpty then unify p "the table's target" b (← oty env [] B)
  pure (.rel (.lit p a b ps env.gdef) a b)

/-- The pair `⟨x, y⟩` at `p`, lifted when one of them is a family and `m` an index. -/
def pairArg (m : Option OTy) (p : Pos) (x y : Arg) : M Arg :=
  match m, x.isFam || y.isFam with
  | some I, true => do let r ← lPair p (← famOf I p x) (← famOf I p y); pure (.fam r.1 I r.2.1 r.2.2)
  | _, _ => do
    let (q, s, t) := x.plain; let (r, s', t') := y.plain
    unify p "the source of the pair's second part" s' s
    pure (.rel (.pair q r) s (.prod t t'))

/-- `rank(D)` for the program's dictionary `D`, which an order at `sym` goes through (`symOrd`); none where the program
    has no dictionary or no `rank`. -/
def symRank (env : Env) (p : Pos) : M (Option Pre) := do
  match env.dict.bind (env.params.lookup ·), env.def? "rank" with
  | some a, some df =>
    let a' := match a with | .rel (.var _ k s t x) u v => .rel (.var p k s t x) u v | a => a
    let (q, _, _) := (← settle none p [a'] (← df.apply p [a'])).plain; pure (some q)
  | _, _ => pure none

/-- `α` at a declared list view `v`: the prelude's tree `[nil, cons]`, `[nil, snoc]` on the array; on `L⁺(A)` the row
    `α` (`alphaNonEmpty`), a map (`Tm.isMap`), so `P(α)` runs as `E(α)`. Built from the parts, not by `elabE` on the
    text, which is no subterm of `α`. -/
def alphaView (env : Env) (p : Pos) (v : ListView) : M Arg := do
  if v == .nonEmpty then return ← constant env p (.prim alphaNonEmpty.sym) []
  let name (n : String) : M (Pre × OTy × OTy) := match env.def? n with
    | some d => do pure (← settle none p [] (← d.apply p [])).plain
    | none => throw ⟨p, "α on μ(…) needs the prelude; import Rel.Programs.Prelude.Lean"⟩
  let (a, sa, ta) ← name "nil"
  let (b, sb, tb) ← if v == .snoc then name "snoc" else pure (← constant env p (.prim "cons") []).plain
  unify p "the target of the case's second part" tb ta
  pure (.rel (.junc a b sa sb) (.sum sa sb) ta)

/-- `x y`, the composition of two elaborated factors at `p`, lifted to the index when either is a family (§e). -/
def composeArgs (m : Option OTy) (p : Pos) (x y : Arg) : M Arg := do
  let z ← match m, x.isFam || y.isFam with
    | some I, true =>
      let r ← match x, y with
        | .fam .., .rel q s t => lThen p (← famOf I p x) (q, s, t)
        | _, _ => do lComp I p (← famOf I p x) (← famOf I p y)
      pure (.fam r.1 I r.2.1 r.2.2)
    | _, _ =>
      let (q, s, t) := x.plain; let (r, s', t') := y.plain
      unifyC p "the source of the right factor of a composition" s' t
      pure (.rel (Pre.compFuse q r) s t')
  -- a `∋` whose source the left factor fixed takes its element from it now, so the terms after it see it
  if let .rel (.mem s e) .. := y then settleMem p "the source of ∋, [A] or P(A)" s e
  pure z

mutual

/-- Elaborate `e` in the mode `m`: plain, or the body of a definition lifted to the index `I`. -/
def elabE (env : Env) (m : Option OTy) : Expr → M Arg
  | .name p n => do
    match env.params.lookup n with
    -- a fixed point's variable at the place it is used, which its errors name
    | some (.rel (.var _ k a b x) s t) => pure (.rel (.var p k a b x) s t)
    | some a => pure a
    | none => match env.def? n with
      | some d =>
        if d.arity == 0 then (do settle m p [] (← d.apply p []))
        else throw ⟨p, s!"'{n}' takes {d.arity} arguments, found none"⟩
      | none => throw ⟨p, s!"unknown name '{n}'"⟩
  -- `fam fun i => body` (`Expr.lift`): the body at the key of a family whose index the `fibre`s in it fix; marked,
  -- so no parameter guesses one relation or a family from its type (`bind`). A test's body is already the
  -- coreflexive on the keys whose fibres pass
  | .lift p test b => do
    if m.isSome then return ← elabE { env with fibreRel := true } m b
    let I ← fresh
    let r ← elabE env (some I) b
    if test then pure r else let r ← famOf I p r; pure (.fam r.1 I r.2.1 r.2.2)
  | .fibre p F => do
    if env.fibreRel then return ← elabE { env with fibreRel := false } m F
    let some I := m | throw ⟨p, "fib F i outside a family application fam fun i => …"⟩
    let (q, s, t) := (← elabE env none F).plain
    let a ← fresh; let b ← fresh
    unify p "the index of a family" s I
    unify p "the target of a family, A×B" t (.prod a b)
    pure (.fam q I a b)
  -- `μX : c G(X) S` as written out by hand, `G` read off the types of `c` and `S`, and the children `c ∈_G`
  | .op p .hylo _ [c, s] => inScope do
    if m.isSome then notLiftable p "hylo( )"
    let (qc, a, t) := (← elabE env none c).plain; let (qs, s', b) := (← elabE env none s).plain
    let k ← modifyGet fun st => (st.fixes, { st with fixes := st.fixes + 1 })
    let mc ← Lean.getMCtx
    let (gx, gb, _) ← hyloG p k (zonk mc a) (zonk mc b) (zonk mc t) (zonk mc s')
    unify p "the source of hylo's algebra S, G(B)" s' gb
    pure (.rel (.hylo c.pos k (.comp (.comp qc gx) qs) a b) a b)
  | .op p o objs args => do
    let as ← elabArgs env m [] args
    -- `<` and `≤` at `sym` are `rank(D) < rank(D)°` (`symOrd`): the rank is elaborated here, where `D` is a parameter
    -- the same for the `asc` row, which takes its set as an argument where the two orders take none
    let asc := o == .prim "asc"
    let rk : Option Pre ← match o with
      | .lt | .leq | .prim "asc" => if args.isEmpty != asc then symRank env p else pure none
      | _ => pure none
    if args.isEmpty then do
      let r ← constant env p o objs rk (cmpTest env p o)
      -- `α` at a declared list view is the tree `[nil, cons]`, `[nil, snoc]`, the row α on L⁺(A) (`alphaView`): the
      -- fix is only the declaration, its objects the arrays', so `build` sees `fix F` only for a non-list `F`
      if let (.alpha, .rel _ s t) := (o, r) then
        if let .fix F := zonk (← Lean.getMCtx) t then
          if let some (v, _) := F.listView (· == env.one) then
            let (q, s', t') := (← alphaView env p v).plain
            unifyC p "the source of α, F(fix F)" s' s; unifyC p "the target of α, fix F" t' t
            return .rel q s t
      pure r
    else match m with
        | some I => if as.any Arg.isFam then appliedL I p o as else applied env p o (as.map Arg.plain)
        | none => do
          let r ← applied env p o (as.map Arg.plain)
          match r with
          | .rel q s t => pure (if asc then .rel (.ranked q rk) s t else r)
          | r => pure r
  | .app p n args => do
    let as ← elabArgs env m ((env.def? n).map (·.tys) |>.getD []) args
    match env.def? n with
    | some d =>
      if d.arity != as.length then throw ⟨p, s!"'{n}' takes {d.arity} arguments, found {as.length}"⟩
      let r ← settle m p as (← d.apply p as)
      -- `asc` is the prelude's definition; at `sym` its set goes through the ranks as the row's did (`.ranked`)
      match env.res n, r with
      | .ext e, .rel q s t =>
        if m.isNone && iascRow.isDef e.const then pure (.rel (.ranked q (← symRank env p)) s t) else pure r
      | _, r => pure r
    | none => throw ⟨p, s!"unknown name '{n}'"⟩
  -- `R n S`: the definition declared `_n_`, given `R` and `S` (§c)
  | .inf p n a b => do
    let x ← elabE env m a; let y ← elabE env m b
    match env.infix? n with
    | some d => settle m p [x, y] (← d.apply p [x, y])
    | none => throw ⟨p, s!"unknown infix operator '{n}'"⟩
  | .comp (.bin p .symDiv (.op _ .id [] []) (.op _ .mem [] [])) (.op _ .E [] [x]) =>
    return singletonImage p (← elabE env m x)
  -- composition is associative: `(𝟙÷∋)E(X)` is the one factor `Λ(X)` however the chain around it is grouped
  | .comp (.comp a (.bin q .symDiv (.op _ .id [] []) (.op _ .mem [] []))) (.op p .E [] [x]) => do
    composeArgs m p (← elabE env m a) (singletonImage q (← elabE { env with foldOver := none } m x))
  | .comp a b => do
    let x ← elabE env m a
    let p := b.pos
    -- `Xest(Q)`, `Xfront(Q)` with `Q` a family: they run one `Q` on every array, so the rows of §e work on
    -- `G ≜ X∋`, the values of each key (a lifted `Λ` of `front`'s definition would need `[x]`'s universe, which it
    -- has none); a closed `Q` takes the closed row below. `front`, `est` are the prelude's, found by their rows' constants.
    let named (r : Prim) := match b with
      | .app _ n [_] => match env.res n with | .ext e => r.isDef e.const | _ => false
      | _ => false
    let front := named frontRow
    let est := named estRow
    let q? ← match m, b with
      | some _, .app _ _ [qe] => do
        if front || est then do let y ← elabE env m qe; pure (if y.isFam then some y else none) else pure none
      | _, _ => pure none
    -- `X⦇R⦈` with `R` a family: the fold keyed by the index, on the arrays `X` gives each key (§e)
    let fold? ← match m, b with
      | some _, .fold _ false r => do
        let (y, z) ← foldParts env m p (← match r with
          | .junc _ a s => do pure (.inl (← elabE env m a, ← elabE env m s))
          | r => do pure (.inr (← elabE env m r)))
        pure (if y.isFam || z.isFam then some (y, z) else none)
      | _, _ => pure none
    if let (some I, some (y, z)) := (m, fold?) then
      let r ← lFold I p (← famOf I p x) (← famOf I p y) (← famOf I p z)
      return .fam r.1 I r.2.1 r.2.2
    match m, q? with
    | some I, some q => do
      -- `∋` at the object `X` gives each key, `[e]` or `P(e)` (`est` on a set, `Rel.Prelude.estSet`)
      let F ← famOf I p x; let e ← fresh
      let c := match zonk (← Lean.getMCtx) F.2.2 with | .set _ => OTy.set e | _ => .arr e
      let G ← lThen p F (.mem c e, c, e)
      let Q ← famOf I p q
      let r ← if est then do lSame p Pre.meet G (← lLdiv I p (lConv G) (lConv Q))
        else do pure (lLam I none (← lSame p Pre.diff G (← lComp I p G (← lSame p Pre.diff Q (lConv Q)))))
      pure (.fam r.1 I r.2.1 r.2.2)
    | _, _ =>
      -- a fold takes its source from the left factor: at `fix F` it is `hylo(α°, h)` (`hyloFold`); `foldOver` carries
      -- `F` to the fold itself, which is `b` when it is set
      let fo ← match b with | .fold .. => fixSource m x | _ => pure none
      composeArgs m p x (← elabE { env with foldOver := fo } m b)
  | .bin p o a b => do
    let x ← elabE env m a; let y ← elabE env m b
    match m, x.isFam || y.isFam with
    | some I, true => binaryL I p o x y
    | _, _ => binary p o x.plain y.plain
  | .conv p a => do
    -- `build` pushes the converse to the leaves when the term runs on demand (`convTm`)
    match ← elabE env m a with
    | .fam q i s t => let r := lConv (q, s, t); pure (.fam r.1 i r.2.1 r.2.2)
    | .rel q s t => pure (.rel (.conv (.close p q s "R°")) t s)
  | .compl p a => do
    match ← elabE env m a with
    | .fam q i s t => let r := lCompl i p (q, s, t); pure (.fam r.1 i r.2.1 r.2.2)
    | .rel q s t => pure (.rel (.diff (.top p s t none) q) s t)
  | .pair p a b => do pairArg m p (← elabE env m a) (← elabE env m b)
  -- `V` at this use's object (an object variable's, the call's), each element `w` of it put for `v` as the literal
  -- `{(∗,w)} : 1 ⟶ V`; the results nested pairs, left to right
  | .each p v o b => do
    let ws ← eachWords env [] p o
    let xs ← ws.mapM fun w => do
      let e ← litArg env p [(.leaf "∗", .leaf w)] (some (.name p "1", o))
      elabE { env with params := (v, e) :: env.params } m b
    match xs with
    | x :: xs => xs.foldlM (pairArg m p) x
    | [] => throw ⟨p, s!"`{o.show}` has no element: a product over it has no component"⟩
  | .junc p a b => do
    let x ← elabE env m a; let y ← elabE env m b
    match m, x.isFam || y.isFam with
    | some I, true => let r ← lJunc p (← famOf I p x) (← famOf I p y); pure (.fam r.1 I r.2.1 r.2.2)
    | _, _ =>
      let (q, s, t) := x.plain; let (r, s', t') := y.plain
      unify p "the target of the case's second part" t' t
      pure (.rel (.junc q r s s') (.sum s s') t)
  | .fold p d r => do
    -- a declared list view fixes the algebra the fold reads (design H §2.2): cons `A×B` (right fold), snoc `B×A`
    -- (left fold), nonEmpty `[w, S]` (the prelude's `fold1`); any other `fix F` is `hylo(α°, h)`
    let view ← match env.foldOver with
      | none => pure none
      | some F => match F.listView (· == env.one) with
        | some (v, A) => pure (some (F, v, A))
        | Option.none => return ← hyloFold env p F (← elabE { env with foldOver := none } none r)
    let env := { env with foldOver := none }
    if view.isSome && d then throw ⟨p, "⦇h⦈ʳ on a declared μ(…): the declaration fixes the fold; write ⦇h⦈"⟩
    if let some (_, .nonEmpty, A) := view then
      let some fold1 := env.def? "fold1"
        | throw ⟨p, "⦇h⦈ on μ(A + A×X) is the prelude fold1(w, S); import Rel.Programs.Prelude.Lean"⟩
      let (w, S) ← match r with
        | .junc _ a s => do pure (← elabE env none a, ← elabE env none s)
        | r => do let x ← elabE env none r; pure (← foldInj env none p x .inl, ← foldInj env none p x .inr)
      let (q, s, t) := (← settle none p [w, S] (← fold1.apply p [w, S])).plain
      unify p "the source of the fold, the declared list" s (.arr A)
      -- `fold1` reads the array, so `L⁺(A)` is first read as one (`toList`)
      let (l, ls, lt) := (← constant env p (.prim toListRow.sym) []).plain
      unify p "the source of toList, the declared list" ls (.nonEmpty A); unify p "the target of toList" lt s
      return .rel (.comp l q) (.nonEmpty A) t
    let d := match view with | some (_, v, _) => v == .cons | none => d
    let (x, y) ← foldParts env m p (← match r with
      | .junc _ a s => do pure (.inl (← elabE env m a, ← elabE env m s))
      | r => do pure (.inr (← elabE env m r)))
    if x.isFam || y.isFam then
      throw ⟨p, "⦇R⦈ given a family is not liftable on its own: its arrays come from its left, X⦇R⦈ (§e), a left fold"⟩
    let (q, v, v') := x.plain; let (r, ev, w) := y.plain
    unify p "the fold's start, a coreflexive" v' v
    let e ← fresh
    unify p "the source of the fold's step" ev (if d then .prod e v else .prod v e)
    unify p "the target of the fold's step" w v
    let src ← match view with
      | some (F, _, A) => do unify p "the source of the fold, the declared list" (.arr e) (.arr A); pure (.fix F)
      | none => pure (.arr e)
    pure (.rel (.fold d (.close p q v "the fold's start is read whole") r) src v)
  | .lit p ps ty => litArg env p ps ty
  -- a built term, as a closed definition is (`walk`)
  | .col p s c => do let (r, a, b) ← MonadExcept.ofExcept (colOf env p s c); settle m p [] (.rel (.tm r) a b)
  -- `X : a ⟶ b` in scope in the body, which has that type and is monotonic in `X`; `ν` from the conjuncts
  -- without `X`, `μ` from `𝟘` on any object, its rounds capped at run time (`muCap`)
  -- the item elaborated once and computed once: a parameter of the term it scopes over, which binds every name in
  -- scope as its parameters too (`callOf`), so the call's body reads no variable of the caller; its variable is
  -- numbered by the binders around it (`inScope`), so every use of the definition binds the same one
  | .whr p x e b => do
    let a ← elabE env m e
    callOf env p x ((x, a) :: env.params) fun env' => elabE env' m b
  | .fix p least x b => inScope do
    let fx := s!"{if least then "μ" else "ν"}{x}"
    if m.isSome then notLiftable p fx
    let a ← fresh; let c ← fresh
    let k ← modifyGet fun s => (s.fixes, { s with fixes := s.fixes + 1 })
    let (q, s, t) := (← elabE { env with params := (x, .rel (.var p k a c none) a c) :: env.params } none b).plain
    unify p s!"the source of {fx}'s body" s a; unify p s!"the target of {fx}'s body" t c
    if let some e := q.polarity k fx x true "" then throw e
    let S := q.bound k
    if !least && S.isNone then
      throw ⟨p, s!"{fx} needs a bound: write S ∩ φ with S not mentioning {x} (⊤(A,B) for the whole object)"⟩
    pure (.rel (.fix p least k x S q a c) a c)

/-- The arguments `es` of a call, `tys` the callee's declared parameter types: a table literal at a declared type is
    typed by it (`litArg`), not by the objects that hold its words. -/
def elabArgs (env : Env) (m : Option OTy) (tys : List (Option (OExp × OExp)) := []) :
    List Expr → M (List Arg)
  | [] => pure []
  | e :: es => do
    let a ← match e, tys.head? with
      | .lit p ps none, some (some ty) => litArg env p ps (some ty) (callee := true)
      | _, _ => elabE env m e
    pure (a :: (← elabArgs env m tys.tail es))

end

/-- A declared type matched against an argument's: the variables' objects so far, no match, or a variable met
    at two objects. -/
inductive Match
  | ok (vs : List (String × OTy))
  | no
  | clash (n : String) (o o' : OTy)

/-- `t` as `mk a b`, an unsolved variable solved to that form; none when `t` is another object. -/
def split (_p : Pos) (mk : OTy → OTy → OTy) (t : OTy) : M (Option (OTy × OTy)) := do
  let a ← fresh; let b ← fresh
  if ← defEq t (mk a b) then let mc ← Lean.getMCtx; pure (some (zonk mc a, zonk mc b)) else pure none

def Match.bind (r : Match) (k : List (String × OTy) → M Match) : M Match :=
  match r with | .ok vs => k vs | r => pure r

/-- First-order matching of the declared `o` against `t`, extending the instantiation `vs`: a variable takes
    the object it meets, once; a declared object unifies. -/
partial def pmatch (env : Env) (p : Pos) (vs : List (String × OTy)) : OExp → OTy → M Match
  | .var _ n, t => match vs.lookup n with
    | none => pure (.ok ((n, t) :: vs))
    | some o => do
      if ← defEq t o then pure (.ok vs) else let mc ← Lean.getMCtx; pure (.clash n (zonk mc o) (zonk mc t))
  | .prod x y, t => do match ← split p .prod t with
    | some (a, b) => (← pmatch env p vs x a).bind (pmatch env p · y b)
    | none => pure .no
  | .sum x y, t => do match ← split p .sum t with
    | some (a, b) => (← pmatch env p vs x a).bind (pmatch env p · y b)
    | none => pure .no
  | .list x, t => do match ← split p (fun a _ => .arr a) t with
    | some (a, _) => pmatch env p vs x a
    | none => pure .no
  | .set x, t => do match ← split p (fun a _ => .set a) t with
    | some (a, _) => pmatch env p vs x a
    | none => pure .no
  | .nonEmpty x, t => do match ← split p (fun a _ => .nonEmpty a) t with
    | some (a, _) => pmatch env p vs x a
    | none => pure .no
  | .bag _, _ => pure .no
  -- a parametric object at a variable not met yet (`Line(W)` in a parameter's type): its body is matched, then each
  -- argument against what its parameter met there, so the variable is taken from inside the object
  | o@(.app _ n as), t => do
    if let some (xs, body) := env.pf? n then
      if xs.length == as.length && !o.vars.all (vs.lookup · |>.isSome) then
        match ← pmatch env p [] body t with
        | .ok ws => return ← (xs.zip as).foldlM (fun r (x, a) => r.bind fun vs => match ws.lookup x with
            | some o => pmatch env p vs a o
            | none => pure .no) (Match.ok vs)
        | _ => return .no
    let O ← oty env vs o
    pure (if ← defEq t O then .ok vs else .no)
  -- a declared name or a `⟨θ ↦ A⟩` is one object once resolved, at the variables met so far
  | o@(.name ..), t | o@(.each ..), t | o@(.fix ..), t => do
    let O ← oty env vs o
    pure (if ← defEq t O then .ok vs else .no)

/-- The objects `o` names, outside a parametric object's name. -/
partial def _root_.Rel.Lang.OExp.objNames : OExp → List String
  | .name _ n => [n]
  | .prod a b | .sum a b | .each _ a b => a.objNames ++ b.objNames
  | .list a | .set a | .nonEmpty a | .bag a | .fix _ a => a.objNames
  | .app _ _ as => as.flatMap (·.objNames)
  | .var .. => []

/-- In another program's definition (`Env.home`), each alias of a number object its types name (`abbrev I : Obj :=
    Obj.long`) is, to Lean, every object stored at that atom (`I.U := range 0 15` adds only a universe): at a use it is
    an object variable (`objKey`), fixed by the arguments or the expected type, so a definition of an imported
    `rel_module` takes the importer's objects. -/
def seedAliases (env : Env) (tys : List (OExp × OExp)) (vs : List (String × OTy)) : M (List (String × OTy)) := do
  if !env.home then pure vs else
  (tys.flatMap fun (x, y) => x.objNames ++ y.objNames).eraseDups.foldlM (fun vs n => do
    if (vs.lookup (objKey n)).isSome || (env.numAlias? n).isNone then pure vs else return (objKey n, ← fresh) :: vs) vs

/-- `x ⟶ y` matched against `s ⟶ t`. -/
def both (env : Env) (p : Pos) (vs : List (String × OTy)) (x y : OExp) (s t : OTy) : M Match := do
  (← pmatch env p vs x s).bind (pmatch env p · y t)

/-- Bind a parameter to its argument: one relation, or, for a declared `S : A ⟶ B` given `I ⟶ A×B`, a family
    with the index `I` (§e). `vs` is the use's instantiation of the object variables so far. -/
def bind (env : Env) (p : Pos) (P : Param) (a : Arg) (vs : List (String × OTy)) :
    M ((String × Arg) × Option OTy × List (String × OTy)) := do
  match P.ty, a with
  | none, .rel .. => pure ((P.name, a), none, vs)
  | none, .fam .. =>
    throw ⟨p, s!"parameter '{P.name}' is given a family but declares no type; write '{P.name} : A ⟶ B'"⟩
  | some (x, y), a => do
    let sv ← save; let mc := sv.2.meta.mctx
    let decl := s!"'{P.name} : {x.show} ⟶ {y.show}'"
    let clash (r : Match) (s t : OTy) : M Unit := match r with
      | .clash n o o' => throw ⟨p, s!"`{n}` in the type of '{P.name}' is both {o} and {o'}: {decl} given {s} ⟶ {t}"⟩
      | _ => pure ()
    match a with
    | .fam q i s t =>
      match ← both env p vs x y s t with
      | .ok vs => pure ((P.name, .fam q i (← oty env vs x) (← oty env vs y)), some i, vs)
      | r => do restore sv; clash r (zonk mc s) (zonk mc t); throw ⟨p, s!"{decl} given a family of fibre {zonk mc s} ⟶ {zonk mc t}"⟩
    | .rel q s t =>
      -- one relation `A ⟶ B` first; failing that, a family `I ⟶ A×B` (§e). A `∋` whose open source the first made
      -- no container (`M(∋)` at `S : X ⟶ X`) cannot be that relation: its source is the family's index
      let r ← both env p vs x y s t
      let mc' ← Lean.getMCtx
      let mems := q.openSrcs.all fun (s, b?) => b?.isNone || (zonk mc' s matches .arr _ | .set _ | .mv _)
      if let .ok vs := r then if mems then return ((P.name, a), none, vs)
      restore sv
      let r' ← match ← split p .prod t with
        | some (u, v) => both env p vs x y u v
        | none => pure .no
      if let .ok vs := r' then return ((P.name, .fam q s (← oty env vs x) (← oty env vs y)), some s, vs)
      restore sv
      let s := zonk mc s; let t := zonk mc t
      clash r s t; clash r' s t
      throw ⟨p, s!"{decl} given {s} ⟶ {t}: neither {x.show} ⟶ {y.show} nor a family I ⟶ {x.render true}×{y.render true}"⟩

/-- The projection of `(I₀×I₁)×…×Iₙ`, left-nested over the factors `ix`, onto the factor `k`. -/
def proj (ix : Array OTy) (k : Nat) : Pre := go (ix.size - 1)
where
  pre (m : Nat) : OTy := (ix.toList.take (m + 1)).tail.foldl .prod (ix.toList.headD default)
  go : Nat → Pre
    | 0 => .id (pre 0)
    | m + 1 =>
      if m + 1 == k then .outr (pre m) (ix.toList.getD (m + 1) default)
      else if m + 1 > k then .comp (.outl (pre m) (ix.toList.getD (m + 1) default)) (go m)
      else .id (pre (m + 1))

/-! ### Declared types -/

mutual
def OTy.mvs : OTy → List Lean.MVarId
  | .mv k => [k]
  | .prod a b | .sum a b => a.mvs ++ b.mvs
  | .arr a | .set a => a.mvs
  | .base _ => []
  | .fix F => F.mvs
def PF.mvs : {c : Bool} → PF OTy c → List Lean.MVarId
  | _, .one | _, .X _ => []
  | _, .const A => A.mvs
  | _, .sum f g _ | _, .prod f g _ => f.mvs ++ g.mvs
end

mutual
def OTy.bases : OTy → List String
  | .base n => [n]
  | .prod a b | .sum a b => a.bases ++ b.bases
  | .arr a | .set a => a.bases
  | .mv _ => []
  | .fix F => F.bases
def PF.bases : {c : Bool} → PF OTy c → List String
  | _, .one | _, .X _ => []
  | _, .const A => A.bases
  | _, .sum f g _ | _, .prod f g _ => f.bases ++ g.bases
end

mutual
/-- `x` with each named variable `s` gives replaced, inside a `fix F`'s constants too (`L⁺(A) = μ(F(A))`). -/
def OTy.subst (s : String → Option OTy) : OTy → OTy
  | .base n => (s n).getD (.base n)
  | .prod a b => .prod (a.subst s) (b.subst s)
  | .sum a b => .sum (a.subst s) (b.subst s)
  | .arr a => .arr (a.subst s)
  | .set a => .set (a.subst s)
  | .mv m => .mv m
  | .fix F => .fix (F.subst s)
def PF.subst (s : String → Option OTy) : {c : Bool} → PF OTy c → PF OTy c
  | _, .one => .one
  | _, .X i => .X i
  | _, .const A => .const (A.subst s)
  | _, .sum f g h => .sum (f.subst s) (g.subst s) h
  | _, .prod f g h => .prod (f.subst s) (g.subst s) h
end

/-- Let-generalisation of the body `x` of the definition `n`: each object it made (a metavariable numbered from `k`
    on) that is still open and that neither a use nor the result reaches (`keep`) becomes the object variable `n#i`.
    No use determines it, so every use has it at the one object a constant builds a variable at, `.long` (`objOf`
    of a name no declaration holds), and its number checks run there (`numObj`, `numCheck`). A literal's or a
    `nil`'s open object is left to `settleOpen`; a `check` is no definition, so an object open there is refused. -/
def generalise (n : String) (p : Pos) (k : Nat) (keep : List OTy) (x : Pre) : M Unit := do
  let mc ← Lean.getMCtx
  let held := (keep ++ x.openSrcs.flatMap (fun (s, b) => s :: b.toList) ++ x.lits.flatMap fun (_, a, b, _) => [a, b]).flatMap fun o => (zonk mc o).mvs
  let made := ((← get).made.takeWhile fun m => (mc.findDecl? m).all (·.index ≥ k)).filterMap fun m =>
    (mc.findDecl? m).map (m, ·)
  let own := made.filter fun (m, d) => !mc.eAssignment.contains m && d.type == .const ``Obj [] && !held.contains m
  (own.mergeSort (·.2.index ≤ ·.2.index)).zipIdx.forM fun ((m, _), i) => unify p "" (.mv m) (.base s!"{n}#{i}")

/-- The letters an inferred type names its open objects by: `A`…`Z`, a type variable being an upper-case letter that no `obj` of that name is in scope for. -/
def varNames : List String := ("ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList).map Char.toString

/-- `o` with each unsolved variable of `os` named an object variable, `α β …` by first occurrence, skipping the
    names `os` already holds: an inferred type as a declaration writes it. -/
def gen (os : List OTy) (o : OTy) (avoid : List String := []) : OTy :=
  let used := avoid ++ os.flatMap OTy.bases
  let σ := (os.flatMap OTy.mvs).eraseDups.zip (varNames.filter (!used.contains ·))
  let rec go : OTy → OTy
    | .mv k => match σ.lookup k with | some n => .base n | none => .mv k
    | .prod a b => .prod (go a) (go b)
    | .sum a b => .sum (go a) (go b)
    | .arr a => .arr (go a)
    | .set a => .set (go a)
    | o => o
  go o

/-- The body's type `s ⟶ t` against the declared `ty` of `n`, its variables the parameters' at this use (`vs`)
    and fresh otherwise: the declared type determines the objects the body leaves open (§e). -/
def declared (env : Env) (p : Pos) (n : String) (vs : List (String × OTy)) (ty : OExp × OExp) (s t : OTy) :
    M Unit := do
  let vs ← (ty.1.vars ++ ty.2.vars).foldlM (fun vs v => do
    if (vs.lookup v).isSome then pure vs else pure ((v, ← fresh) :: vs)) vs
  let a ← oty env vs ty.1; let b ← oty env vs ty.2
  let mc ← Lean.getMCtx
  try
    unify p "" s a
    unify p "" t b
  catch _ => do
    let s := zonk mc s; let t := zonk mc t
    throw ⟨p, s!"`{n}` is declared {OExp.arrow ty}, but its body is {gen [s, t] s} ⟶ {gen [s, t] t}"⟩

/-- The parameters `ps` with their objects, each declared one's object variables rigid and an undeclared type
    fresh, and `env` with them in scope: a signature read with no use (`inferSig`, a theorem's statement). Given a
    position `at?`, each parameter is a variable of its own (`Pre.var`, as `callOf` binds one), numbered from 0 in
    order, so a term built from it is `Tm.var k` and its denotation is read under every `ρ`. -/
def bindSig (env : Env) (ps : List Param) (at? : Option Pos := none) : M (List (String × OTy × OTy) × Env) := do
  let bs ← ps.mapM fun P => do
    match P.ty with
    | some (x, y) =>
      let vs := (x.vars ++ y.vars).map fun v => (v, OTy.base v)
      pure (P.name, ← oty env vs x, ← oty env vs y)
    | none => pure (P.name, ← fresh, ← fresh)
  let ps' ← bs.mapM fun (q, s, t) => match at? with
    | some p => do pure (q, .rel (.var p (← modifyGet fun st => (st.fixes, { st with fixes := st.fixes + 1 })) s t none) s t)
    | none => pure (q, .rel (.zero s t) s t)
  pure (bs, { env with params := ps' })

/-- The type of `n`, as `typesOf` prints it: each parameter's (declared, its variables kept as written, or
    inferred) and the body's, open objects named as variables; what a definition missing one should write. -/
def inferSig (env : Env) (n : String) (ps : List Param) (b : Body) : M String := do
  let (bs, env') ← bindSig env ps
  let r ← match b with
    | .rel e => do let (_, s, t) := (← elabE env' none e).plain; pure (some (s, t))
    | .test e f => do let _ ← elabE env' none e; let _ ← elabE env' none f; pure none
  let mc ← Lean.getMCtx
  let os := (bs.flatMap fun (_, s, t) => [s, t]) ++ (match r with | some (s, t) => [s, t] | none => [])
  let os := os.map (zonk mc)
  -- a variable is not a name in scope (§e), nor the one being defined
  let avoid := n :: env.defs.map (·.1) ++ env.objs.map (·.1)
  let arr (s t : OTy) := s!"{gen os (zonk mc s) avoid} ⟶ {gen os (zonk mc t) avoid}"
  pure (sigText n ((ps.zip bs).map fun (P, q, s, t) => (q, some ((P.ty.map OExp.arrow).getD (arr s t))))
    (r.map fun (s, t) => arr s t))

/-- The class of a family argument's index `j?` among the distinct indices `ix` so far, by first occurrence, and
    `ix` with it (§e); `none` for a relation. A definition (`mkDef`) and a call of it (`Expand.callDef`) both number
    by it, so the call lines up with the definition. -/
def idxClass (ix : Array OTy) : Option OTy → M (Array OTy × Option Nat)
  | none => pure (ix, none)
  | some j => do
    for h : k in [0:ix.size] do
      if ← defEq j (ix[k]'h.upper) then return (ix, some k)
    pure (ix.push j, some ix.size)

section Num

variable (objs : Objs) (mc : Lean.MetavarContext) (dp : Pos)

def internal {α : Type} (what : String) : Except Err α := throw ⟨dp, .internal what⟩

/-- The element `w` of the declared base object `o`: its position among the named elements, or the number. -/
def code (p : Pos) (o : OTy) (w : String) : Except Err Int64 :=
  match zonk mc o with
  | .base n => match objs.lookup n with
    | some i =>
      -- a numeral at an object variable whose checks are left to each use: that build is never emitted, and each use
      -- reads the word at the object it puts there (`numCheck`), so no code is read here
      if i.deferred && (numParts w).isSome then pure 0 else
      -- a number object's words are `wordAt`'s at its atom; one at another atom than `i64` holds no long (`litCol`)
      if i.num then match i.obj with
        | .long => (wordAt p n .i64 w).map (·.toInt64)
        | o => throw ⟨p, s!"{w} at {n}, an object of {repr o}: no long"⟩
      else match i.range, (i.elems.idxOf? w).bind (i.codes[·]?), w.toInt? with
      | some (lo, hi), _, some k => if lo ≤ k ∧ k ≤ hi then pure (Int64.ofInt k)
          else throw ⟨p, s!"{w} is not in {n} = {lo}…{hi}"⟩
      | none, some k, _ => pure k
      | none, none, some k =>
        -- each call checks its object holds the number (`build`'s `.call`)
        if i.ovar then
          if i.obj == .long then pure (Int64.ofInt k)
          else throw ⟨p, s!"the number {w} at {n}, an object variable its constant is generic over"⟩
        else throw ⟨p, s!"'{w}' is not an element of {n}"⟩
      | _, _, _ => throw ⟨p, s!"'{w}' is not an element of {n}"⟩
    -- no `ObjInfo`: a variable `generalise` made (`n#i`), the number object `.long` as `objOf` reads it
    | none => (wordAt p n .i64 w).map (·.toInt64)
  | o => throw ⟨p, s!"a literal relates elements of declared objects, found {o}"⟩

/-- The column of a literal's side of object `o`, its `n` rows' sides `rows`: a long column of codes at a leaf,
    the pair of the two parts' columns at a product, at an array the column of all its elements row after row
    as the payload, row `i` the slice `[lo i, hi i)`. `o` is zonked. -/
def litCol (p : Pos) (n : USize) (o : OTy) (rows : List Tup) : Except Err ((A : Obj) × Vals A n) :=
  match o with
  | .prod x y => do
    let ⟨A, u⟩ ← litCol p n x (rows.map fun | .pair r _ => r | r => r)
    let ⟨B, v⟩ ← litCol p n y (rows.map fun | .pair _ r => r | r => r)
    pure ⟨.prod A B, (u, v)⟩
  -- a set is stored as its ascending array (`ValsB`): the same columns, each cell first put in its canonical form
  | .arr x | .set x => do
    let set := match o with | .set _ => true | _ => false
    -- never converted: an array literal carries an order a set has not
    let ts ← rows.mapM fun
      | .arr es => if set then throw ⟨p, s!"{(Tup.arr es).show} is an array, and {o}'s value is a set: write {(Tup.set es).show}"⟩ else pure es
      | .set es => if set then pure es else throw ⟨p, s!"{(Tup.set es).show} is a set, and {o}'s value is an array: write {(Tup.arr es).show}"⟩
      | r => throw ⟨p, s!"a literal's element of {o} is {if set then "a set" else "an array"}, found {r.show}"⟩
    let es := ts.flatten
    let what := if set then "literal set elements" else "literal array cells"
    needSize es.length what (fun _ => internal dp what) fun m => do
    let ⟨B, v⟩ ← litCol p m x es
    if set then
      -- each element beside its cell's number: `Vals.nub` of that table is each cell ascending in `kasc`'s order (the
      -- one `ValsB.cellsOkK` checks where the literal enters), each element once; no element is read
      let ix := ts.zipIdx.flatMap fun (t, i) => t.map fun _ => Int64.ofNat i
      if h : ix.length.toUSize = m then
        let c : Arr .i64 m := h ▸ col ix
        (do
          let ⟨k, c', v'⟩ ← Vals.nub (A := .prod .long B) (c, v)
          let w ← Kernel.kscatter .add k c'.enc (← colConst k 1) n 0
          -- `pack 0`: the elements' own payloads laid out again, without the dropped rows' and in the new order
          let z ← Vals.cells n w (← ValsB.pack 0 v')
          pure ⟨.set B, z⟩ : Except String ((A : Obj) × Vals A n)).mapError fun s => ⟨p, s!"a set literal of {o}: {s}"⟩
      else internal dp "literal set cells"
    else
      let ends := (ts.foldl (fun (k, acc) t => (k + t.length, (k + t.length) :: acc)) (0, ([] : List Nat))).2.reverse
      let hi := ends.map Int64.ofNat; let lo := (ends.zip ts).map fun (e, t) => Int64.ofNat (e - t.length)
      if h : lo.length.toUSize = n ∧ hi.length.toUSize = n then
        (let l : Arr .i64 n := h.1 ▸ col lo; let r : Arr .i64 n := h.2 ▸ col hi
         pure ⟨.arr B, ⟨_, l, r, v⟩⟩)
      else internal dp "literal array rows"
  | .mv _ => throw (litOpen objs p rows)
  -- a sum only the context gives, to an empty array's elements: no rows to read
  | .sum x y =>
    if h : n = 0 ∧ rows.isEmpty then h.1 ▸ (do
      let ⟨A, u⟩ ← litCol p 0 x []; let ⟨B, v⟩ ← litCol p 0 y []
      let _ := (u, v)
      match Vals.none (.sum A B) with
      | .ok z => pure ⟨.sum A B, z⟩
      | .error s => throw ⟨p, s!"an empty literal of {o}: {s}"⟩ : Except Err ((A : Obj) × Vals A 0))
    else throw ⟨p, s!"a literal relates elements of declared objects, found {o}"⟩
  | o => do
    -- a one-character string at a word's object is its `char` (`Tup.char?`)
    let rows := rows.map fun r => r.char?.elim r .leaf
    -- an object declared at another atom (`obj F : f64`): each word stored at that atom (`wordAt`)
    if let .base m := o then if let some { ovar := false, obj := .atom t, .. } := objs.lookup m then
      if t != .i64 then
        let ws ← rows.mapM fun
          | .leaf w => wordAt p m t w
          | r => throw ⟨p, s!"a literal's element of {o} is a word, found {r.show}"⟩
        let a := ws.toArray
        if h : a.size = n.toNat ∧ (t ≠ .u1 ∧ t.width.isSome) then
          return ⟨.atom t, Arr.ofFn t n (fun i => a[i.val]'(by have := i.isLt; omega)) h.2⟩
        else return ← internal dp s!"literal rows at {atomName t}"
    let cs ← rows.mapM fun
      | .leaf w => code objs mc p o w
      | r => throw ⟨p, s!"a literal's element of {o} is a word, found {r.show}"⟩
    -- an object stored at `1` (one element, `ObjInfo.obj`): each word checked by `code` above, no column
    if let .base m := o then if let some { obj := .one, .. } := objs.lookup m then return ⟨.one, ()⟩
    if h : cs.length.toUSize = n then (let c : Arr .i64 n := h ▸ col cs; pure ⟨.long, c⟩) else internal dp "literal rows"

/-- The row node `x` runs its definition, not the row (O2): it carries its definition `q` and a `num` variable stands
    for an object no atom of its list stores (a non-atom object, or a declared object of another atom). An object
    variable whose checks are left to each use (`ObjInfo.deferred`) or an open object is decided later. -/
def Pre.textAt : Pre → Bool
  | .prim r _ s t (some _) => r.num.any fun (v, ats) =>
    match (r.sig.2.2.varAt v (zonk mc t)).orElse fun _ => r.sig.2.1.varAt v (zonk mc s) with
    | some (.base n) => !(objs.lookup n).any (·.deferred) && !ats.contains (storeAtom objs n)
    | some (.mv _) | none => false
    | some (.prod _ _) => !r.pointwise
    | some _ => true
  | _ => false

/-- The number checks of the node `x` at its solved objects: the number objects it computes on (`numsAt`, read by
    `settleLit` too), `$`'s `castOK`, and a literal's words read at its objects (`litCol`). `build` runs them; a use of a generic definition runs them on its expansion
    first, so the error names the use and the objects its variables were given (`mkDef`). An object the use has not
    solved yet is checked when `build` reaches it. -/
def numCheck (x : Pre) : Except Err Unit := do
  -- a node that runs its definition is checked where `build` builds that definition
  if x.textAt objs mc then return
  x.numsAt mc |>.forM fun (o, op, ok) =>
    if (zonk mc o).mvs.isEmpty then discard (numObj objs mc dp o op ok) else pure ()
  match x with
  | .prim r _ s t _ => do
    -- `$` is typed by unification at any two objects; which atoms it joins is `castOK`'s, read off their formats
    if r.sym == "$" && (zonk mc s).mvs.isEmpty && (zonk mc t).mvs.isEmpty then
      let A ← objOf objs dp (zonk mc s); let B ← objOf objs dp (zonk mc t)
      let nm : Obj → String := fun | .atom a => atomName a | _ => "no atom"
      let dfr (o : OTy) : Bool := match zonk mc o with | .base n => (objs.lookup n).any (·.deferred) | _ => false
      unless dfr s || dfr t || (match A, B with | .atom a, .atom b => QAtomicType.castOK a b | _, _ => false) do
        throw ⟨dp, s!"$ from {zonk mc s} ({nm A}) to {zonk mc t} ({nm B}): not every {nm A} value is a {nm B} \
          value, and $ keeps a number's value"⟩
  | .lit p a b ps _ =>
    [(a, ps.map (·.1)), (b, ps.map (·.2))].forM fun (o, rows) =>
      if (zonk mc o).mvs.isEmpty then discard (litCol objs mc dp p rows.length.toUSize (zonk mc o) rows) else pure ()
  | _ => pure ()

/-- The number checks of the use `u` at the objects the use solved its variables to (`numCheck`), the error naming
    the use and each variable's object; a variable nothing at the use solved is refused, naming it and the definition. -/
def Use.check (u : Use) : Except Err Unit := do
  let us := u.us.map fun (v, o) => (v, zonk mc o)
  if let some (v, _) := us.find? (!·.2.mvs.isEmpty) then
    throw ⟨u.p, s!"{u.ctx}`{u.n}` at this use: nothing here fixes its object variable '{v}' \
      (`{u.n}` : {u.sig}); give the use an expected type: a typed definition, a check against a typed term, or a \
      composition that fixes {v}"⟩
  let xs := match u.row with | some y => if y.textAt objs mc then u.xs else [y] | none => u.xs
  if let .error e := xs.forM (numCheck objs mc u.p) then
    throw ⟨u.p, e.msg.map (s!"{u.ctx}`{u.n}` at this call, where {", ".intercalate (us.map fun (v, o) => s!"{v} is {o}")}: " ++ ·)⟩

end Num

/-- The uses waiting on their objects (`St.uses`) checked, now that the term around them is elaborated and its
    open objects settled (`settleOpen`, a definition's `generalise`). -/
def settleUses : M Unit := do
  let st ← get; let mc ← Lean.getMCtx
  st.uses.forM fun u => match u.check st.objs mc with | .error e => throw e | .ok _ => pure ()
  set { st with uses := [] }

/-- A definition with parameters: its body elaborated at each use, lifted when a declared parameter is given
    a family, its result checked against the declared type `ty`; a test `e ⊑ f` is the coreflexive
    `D − dom(R − S)` of the keys whose fibres pass. -/
def mkDef (env : Env) (n : String) (dp : Pos) (ps : List Param) (body : Body) (ty : Option (OExp × OExp)) :
    Def where
  arity := ps.length
  tys := ps.map (·.ty)
  apply p args := do
    let row ← modifyGet fun st => (st.row, { st with row := none })
    let k := (← Lean.getMCtx).mvarCounter
    settleMems p (args.map (·.plain.1)) false
    -- one instantiation of the object variables per use, shared by the parameters left to right (§e)
    let (bs, vs) ← (ps.zip args).foldlM (fun (bs, vs) (P, a) => do
      let (b, j, vs) ← bind env p P a vs; pure (bs ++ [(b, j)], vs)) ([], ← seedAliases env (ty.toList ++ ps.filterMap (·.ty)) [])
    -- an alias the arguments put an object at holds there only an object stored at its atom
    let mc ← Lean.getMCtx; let objs := (← get).objs
    for (k, o) in vs do
      if let (some x, .base m) := (k.dropPrefix? "@" |>.map (·.toString), zonk mc o) then
        let at? := ((objs.lookup m).orElse fun _ => env.obj? m).bind fun i => match i.obj with | .atom t => some t | _ => none
        unless at? == env.numAlias? x do
          throw ⟨p, s!"`{n}`'s object {x} is an alias of the number object of {repr (env.numAlias? x)}, given {m}, which is stored as {repr at?}"⟩
    -- every variable of the declared types is in scope in the body (`x $ φ`); one the parameters leave open is fresh,
    -- fixed by the body or the declared result (`declared`)
    let tys := ty.toList ++ ps.filterMap (·.ty)
    let vs ← (tys.flatMap fun (x, y) => x.vars ++ y.vars).foldlM (fun vs v => do
      if (vs.lookup v).isSome then pure vs else pure ((v, ← fresh) :: vs)) vs
    let check (s t : OTy) : M Unit := match ty with
      | some ty => declared env p n vs ty s t
      | none => pure ()
    -- the distinct indices `I₀ … Iₙ` of the family arguments, and each family's place among them (§e, mixed terms)
    let (ix, pl) ← bs.foldlM (fun (ix, pl) (_, j?) => do
      let (ix, k?) ← idxClass ix j?; pure (ix, pl ++ [k?])) (#[], ([] : List (Option Nat)))
    -- several indices: the body runs at `(I₀×I₁)×…`, each family re-keyed by its projection
    let idx := ix.toList.head?.map fun i => ix.toList.tail.foldl .prod i
    let bound := (bs.zip pl).map fun (((n, a), _), k?) => match a, k?, idx with
      | .fam q _ s t, some k, some P => if ix.size > 1 then (n, .fam (.comp (proj ix k) q) P s t) else (n, a)
      | _, _, _ => (n, a)
    let gdef := if tys.any (fun (x, y) => !(x.vars ++ y.vars).isEmpty) then some n else none
    let env' := { env with params := bound, ovars := vs, gdef }
    -- the use's objects at the definer's number objects (`bind`'s `objKey`) hold in the whole body, the definer's
    -- other definitions it calls included, whose types name those objects too (`oty` reads `St.objAt`)
    let ob := (← get).objAt
    modify fun st => { st with objAt := vs.filter (·.1.startsWith "@") ++ ob }
    let elabBody : M Arg := do
      match body, idx with
      | .rel e, none => do
        let fo ← declaredSource env' vs e ty
        let r ← callOf env' p n bound fun env'' => elabE { env'' with foldOver := fo } none e
        let (_, s, t) := r.plain; check s t; pure r
      | .rel e, some I => do
        let r ← famOf I p (← elabE env' (some I) e)
        check r.2.1 r.2.2
        pure (.fam r.1 I r.2.1 r.2.2)
      | .test _ _, none => throw ⟨p, s!"the test defined at {dp} needs a family; write `check` for one relation"⟩
      | .test e f, some I => do
        let R ← famOf I p (← elabE env' (some I) e)
        let S ← famOf I p (← elabE env' (some I) f)
        let (d, _) ← lSame p Pre.diff R S
        pure (.rel (.diff (.id I) (.dom d)) I I)
    let r ← tryCatch elabBody fun e => do modify (fun st => { st with objAt := ob }); throw e
    modify fun st => { st with objAt := ob }
    let keep := vs.map (·.2) ++ (r :: args).flatMap fun | .rel _ s t => [s, t] | .fam _ i s t => [i, s, t]
    settleMems p [r.plain.1] false
    generalise n p k keep r.plain.1
    -- a literal written in this body (`Pre.lits`' last part, not one an argument brings) whose open object no use
    -- reaches is read against the objects the definition sees (`settleLit`), as the body's other names are: the
    -- caller's objects are not in its scope, so a use cannot make it ambiguous
    let mc ← Lean.getMCtx
    let reach := keep.flatMap fun o => (zonk mc o).mvs
    let ns := r.plain.1.nums mc
    r.plain.1.lits.forM fun (q, a, b, ps, d) => if gdef.isNone || d != gdef then pure () else
      [(a, ps.map (·.1)), (b, ps.map (·.2))].forM fun (o, ts) =>
        if (zonk mc o).mvs.any reach.contains then pure () else settleLit env.objs ns q d ts o
    -- the number checks a generic body leaves to its uses (`ObjInfo.deferred`), on this expansion once the use has
    -- solved its variables, so the error names the use and each variable's object; a variable the use's expected
    -- type fixes (one only the result names) is solved after this returns, so its use waits (`settleUses`)
    let mc ← Lean.getMCtx
    let rowAt := row.map fun x => Pre.prim x [] r.plain.2.1 r.plain.2.2 (some r.plain.1)
    let u : Use := { p, n, sig := (ty.map OExp.arrow).getD "", us := vs.reverse, xs := r.plain.1.nodes, row := rowAt }
    if gdef.isSome then
      if u.us.all fun (_, o) => (zonk mc o).mvs.isEmpty then
        if let .error e := u.check (← get).objs mc then throw e
      else modify fun st => { st with uses := st.uses ++ [u] }
    pure r

/-! ### Build: the solved objects, the core term -/

/-- The swap `A×B ⟶ B×A`, `⟨π₂,π₁⟩`. -/
def swapTm {A B : Obj} : Tm (.prod A B) (.prod B A) := .pair .outr .outl

/-- `τ(R) = dom(π₂ ∩ π₁R)` for `R` that runs: the pairs `(a,b)` in demand with `a R b`. -/
def pairTest {A B : Obj} (t : Tm A B) : Tm (.prod A B) (.prod A B) :=
  .dom (.meet .outr (.comp .outl t))

/-- `t°` read through one projection of its source `A₁×A₂`: `Zπ₁°` (`.inl Z`) or `Zπ₂°` (`.inr Z`), `Z` run
    on demand. It does not run alone, but a meet with the other projection does (`Proj.meet`). -/
abbrev Proj (B A₁ A₂ : Obj) := Tm B A₁ ⊕ Tm B A₂

/-- `P` before `Zπᵢ°`: `(PZ)πᵢ°`. -/
def Proj.pre {C B A₁ A₂ : Obj} (p : Tm C B) : Proj B A₁ A₂ → Proj C A₁ A₂
  | .inl z => .inl (.comp p z)
  | .inr z => .inr (.comp p z)

/-- `Xπᵢ° ∩ Yπⱼ°`: across the two projections the pair `⟨X,Y⟩`, which runs (`Gen.rpair_eq_meet_proj`); on
    one, `(X∩Y)πᵢ°` (`Gen.meet_comp_conv_graph`). -/
def Proj.meet {B A₁ A₂ : Obj} : Proj B A₁ A₂ → Proj B A₁ A₂ → Tm B (.prod A₁ A₂) ⊕ Proj B A₁ A₂
  | .inl x, .inr y => .inl (.pair x y)
  | .inr x, .inl y => .inl (.pair y x)
  | .inl x, .inl y => .inr (.inl (.meet x y))
  | .inr x, .inr y => .inr (.inr (.meet x y))

/-- `(f x)°` for a spine `f x` whose head has no converse row, given `x°` as `x'`: `r x°` where `f` is a row `r` that is
    its own converse at its relation's converse (`Prim.convArg`, `star(R)° = star(R°)`), else `(f x)°` lazily whole. -/
def convArgTm {A B C D : Obj} (f : Tm A B) (x : Tm C D) (x' : Except String (Tm D C)) : Tm B A :=
  match f, x' with
  | .prim r, .ok u => if r.convArg then .arg (.prim r) u else .conv (.arg f x)
  | _, _ => .conv (.arg f x)

/-- `t` runs first a row's lazy converse (`convTm`'s `(.prim r)°`, run on demand), which needs the side its context
    knows to be the row's domain, so it does not run from its own source. -/
def Tm.lazyHead {A B : Obj} (δ : Dem) : Tm A B → Bool
  | .conv t => (t matches .prim _) && t.dem δ []
  | .comp R _ => R.lazyHead δ
  | .call _ _ _ _ b => b.lazyHead δ
  | _ => false

mutual

/-- `R°` for `R` run on demand (§a), itself run on demand: pushed to the leaves by `(RS)° = S°R°`,
    `(R∩S)° = R°∩S°` (and `∪`, `−`), `⟨R,S⟩° = π₁R° ∩ π₂S°`, a coreflexive is its own converse, and a builtin
    by its named converse (`cons° = uncons`), and a call by its converse constant (`Tm.call`'s `cv`: `perm` its own,
    a theorem; any other the converse of its body). A side that reads
    its source through one projection is met with one through the other (`convProj`), so `(R×S)° = R°×S°`. A
    closed part is conversed whole. The error is the leaf whose converse does not run on demand. -/
def convTm {A B : Obj} (δ : Dem) (ds : List Bool) (t : Tm A B) : Except String (Tm B A) :=
  if t.dem δ ds = false then pure (.conv t) else
  match t with
  | .val R => pure (.conv (.val R))
  -- a parameter tested on pairs is a coreflexive, its own converse
  | .var k => pure (.var k)
  | .nu k S b => pure (.conv (.nu k S b))
  | .mu k w n b => pure (.conv (.mu k w n b))
  | .uni U => pure (.uni U)
  | .zero => pure .zero
  | .conv R => pure R
  | .ldiv R S U V => pure (.conv (.ldiv R S U V))
  | .rdiv R S U V => pure (.conv (.rdiv R S U V))
  | .id => pure .id
  | .comp R S => do let s ← convTm δ [] S; let r ← convTm δ [] R; pure (.comp s r)
  | .meet R S => match convTm δ [] R, convTm δ [] S with
    | .ok r, .ok s => pure (.meet r s)
    | r, s => do
      let l := match r, s with | .error l, _ => l | _, .error l => l | _, _ => ""
      match (dependent := true) A, R, S with
      | .prod _ _, R, S => match convProj δ R, convProj δ S with
        | .ok x, .ok y => match Proj.meet x y with | .inl p => pure p | .inr _ => throw l
        | _, _ => throw l
      | _, _, _ => throw l
  | .join R S => do let r ← convTm δ [] R; let s ← convTm δ [] S; pure (.join r s)
  | .diff R S => do let r ← convTm δ [] R; let s ← convTm δ [] S; pure (.diff r s)
  -- `⟨R,S⟩° = π₁R° ∩ π₂S°`; with one side's converse only, the other is tested on the pairs it gives:
  -- `⟨π₁R°,π₂⟩τ(S)π₁`, `⟨π₁,π₂S°⟩τ(R°)π₂`
  | .pair R S => match convTm δ [] R, convTm δ [] S with
    | .ok r, .ok s => pure (.meet (.comp .outl r) (.comp .outr s))
    | .ok r, .error _ => pure (.comp (.pair (.comp .outl r) .outr) (.comp (pairTest S) .outl))
    | .error _, .ok s =>
      pure (.comp (.pair .outl (.comp .outr s)) (.comp swapTm (.comp (pairTest R) (.comp swapTm .outr))))
    -- neither runs: each side read through one projection, `⟨π₁P, π₂Q⟩° = ⟨π₁P°, π₂Q°⟩`, i.e. `(P×Q)° = P°×Q°`
    | .error l, .error _ => match A, R, S with
      | .prod _ _, R, S => match convProj δ R, convProj δ S with
        | .ok x, .ok y => match Proj.meet (Proj.pre .outl x) (Proj.pre .outr y) with
          | .inl p => pure p
          | .inr _ => throw l
        | _, _ => throw l
      | _, _, _ => throw l
  -- a row by its converse's row (`cons° = uncons`); any other row's converse is lazy (§0): `(c, a) ∈ r°` is `a r c`,
  -- run by `GenK.conv` on the side its context knows, as `<` is; `build` closes such a leaf with its source's universe
  -- (`buildLeaves`)
  | .prim r => match r.conv.bind Prim.find? with
    | some r' => pure (.prim r')
    | none => pure (.conv (.prim r))
  -- a constant's plan on demand: its converse constant at the same arguments; with none, read whole on its
  -- source's universe. `c° = c` is a theorem (`perm`); any other converse is the body's, `c'` its constant
  | .call ks c (some c') os b =>
    -- a theorem `c° = c` at `B ≠ A` is ill-typed: an error, so `ConvOK`'s self clause is read only at `A = B`
    if c' = c then (if h : B = A then by obtain rfl := h; exact pure (.call ks c (some c) os b) else throw s!"`{c}`")
    else do let u ← convTm (Dem.args ks ds) [] b; pure (.call ks c' (some c) os u)
  | .call _ c none .. => throw s!"`{c}`"
  -- a closed spine under a demand argument (a whole row, `Tm.whole`) has no converse spine: `convTm f` gives `f°`
  -- a spine whose row has no converse row is `r x°` where `r` is its own converse at its relation's (`convArgTm`),
  -- else conversed lazily whole, `(r x)°`, as `GenK.conv` runs it
  | .arg f x => let d := x.dem δ []; if f.dem δ (d :: ds) then do
      match ← convTm δ (d :: ds) f with | .conv _ => pure (convArgTm f x (convTm δ [] x)) | f' => pure (.arg f' x)
    else throw "a whole row's closed spine"
  | .top _ => throw "⊤"
  | .outl => throw "π₁"
  | .outr => throw "π₂"
  | .pi .. => throw "π(k)"
  | .lam _ => throw "Λ( )"
  | .mem => throw "∋"
  | .inl => pure (.conv .inl)
  | .inr => pure (.conv .inr)
  | .alpha F h => pure (.conv (.alpha F h))
  | .hylo .. => throw "hylo( )"
  | .foldr .. => throw "⦇e,S⦈ʳ"
  | .fold .. => throw "⦇e,S⦈"

/-- `t° = Zπᵢ°` (`Proj`): `π₁° = 𝟙π₁°`, `(RS)° = S°(Zπᵢ°)`, and a meet or pair of two on one projection
    (`Proj.meet`). The error is only that `t` is not of that form: the caller reports its own leaf. -/
def convProj {A₁ A₂ B : Obj} (δ : Dem) (t : Tm (.prod A₁ A₂) B) : Except String (Proj B A₁ A₂) :=
  match t with
  | .outl => pure (.inl .id)
  | .outr => pure (.inr .id)
  -- `s` runs from the projection's value alone: a lazy row converse first cannot (`sum°` in Tardy's `penalty°`), so the
  -- caller tests or reads the side whole
  | .comp R S => do
    let s ← convTm δ [] S
    if s.lazyHead δ then throw "a row's converse run on demand through a projection" else do
      let x ← convProj δ R; pure (Proj.pre s x)
  | .meet R S => do match Proj.meet (← convProj δ R) (← convProj δ S) with
    | .inr z => pure z
    | .inl _ => throw "a meet across both projections"
  | .pair R S => do match Proj.meet (Proj.pre .outl (← convProj δ R)) (Proj.pre .outr (← convProj δ S)) with
    | .inr z => pure z
    | .inl _ => throw "a pair across both projections"
  | _ => throw "not read through one projection"

end

/-- `convTm t`, `t` built from `q`: a `t` on demand reading a parameter run on demand has none, since `convTm` takes
    a variable for a pair test's, its own converse, and such a parameter `R : A ⟶ B` is not (`Pre.onDemand`); a
    closed `t` is conversed whole. -/
def convPre {A B : Obj} (δ : Dem) (q : Pre) (t : Tm A B) : Except String (Tm B A) :=
  if t.dem δ [] && q.onDemand then throw "a parameter run on demand" else convTm δ [] t

/-- A pair test: `τ(R) : A×B ⟶ A×B`, the coreflexive on the pairs `(a,b)` in demand with `a R b`. -/
abbrev Cor := (A : Obj) × (B : Obj) × Tm (.prod A B) (.prod A B)

/-- `R ∩ S` with `S` run on demand and `R` tested: `⟨𝟙,S⟩τ(R)π₂`; `R − S` is this with `𝟙 − τ(S)`. -/
def onPairs {A B : Obj} (s : Tm A B) (c : Tm (.prod A B) (.prod A B)) : Tm A B :=
  .comp (.pair .id s) (.comp c .outr)

/-- `τ(R/S) = 𝟙 − dom(⟨π₁,π₂S⟩(𝟙 − τ(R)))`, `R : A ⟶ C`, `S : B ⟶ C`: no `c` with `b S c` and not `a R c`. -/
def divTest {A B C : Obj} (c : Tm (.prod A C) (.prod A C)) (s : Tm B C) :
    Tm (.prod A B) (.prod A B) :=
  .diff .id (.dom (.comp (.pair .outl (.comp .outr s)) (.diff .id c)))

/-- The column of the one word `0` of the ordered atom `t`: `t`'s literal zero, `ofBits t 0` (`zeroCol_row`). -/
-- `h` by `decide`, never `rfl`: `rfl : isSome _ = isSome _` is ill-typed at `.implicit`, where rw checks it
def zeroCol (t : QAtomicType) (h : t.ordNum.isSome := by decide) : Arr t 1 :=
  -- `wordsFoR #[0]` written out, so run calls the extern and the `wordsFoR` lemmas apply as they are
  Arr.mk (Rel.Kernel.Coc.encode (USize.ofNat32 8 (by decide))
      (#[(0 : UInt64)].foldl (init := .empty) fun acc w => Rel.Column.pushBits acc w 8))
    ((Rel.Verify.wordsFoR_closed #[0] (n := 1) (by simp)).2.2
    (by cases t <;> first | rfl | exact absurd h (by decide)) fun _ i hi => by
      obtain rfl : i = 0 := by simp at hi; omega
      decide +revert) (Rel.Verify.hasNul_wordsFoR #[0])

/-- The converses a program states as theorems `c(ps)° = c'(ps)` (no hypotheses, each side applied to the theorem's
    parameters in order, none for `c° = c'`), `(c, c')` in order: the definitions' source of `convOf`, read off the
    declarations, never kept as a second list. -/
def convs (prog : Program) : List (String × String) :=
  prog.filterMap fun
    | .«theorem» _ _ ps (.conv _ l) r true _ [] _ _ _ => do
      let (c, as) ← at? l; let (c', bs) ← at? r
      let xs := ps.map (·.name)
      if as == xs && bs == xs then some (c, c') else none
    | _ => none
where
  /-- `c(x, …)`, each argument a name, as `c` and the names; `c` alone has none. -/
  at? : Expr → Option (String × List String)
    | .name _ c => some (c, [])
    | .app _ c as => (as.mapM fun (a : Expr) => match a with | .name _ x => some x | _ => none).map (c, ·)
    | _ => none

section Build

variable (objs : Objs) (mc : Lean.MetavarContext) (dp : Pos) (den : Bool)
-- `calls`: a build for a definition's denotation (`Embed.genRel`), never run: each use of a constant stays its call
-- and a closed definition its nullary call, so the meaning reads the callee's `rel` instead of its body inlined
variable (calls : Bool)

def toObj (o : OTy) : Except Err Obj := objOf objs dp (zonk mc o)

mutual
/-- Whether `o` names no object variable: a constant generic over `X` is built at a placeholder of `X` and run at the
    object of each use (`Tm.instObj`), so what holds of the placeholder (`Obj.flat`) is not known of `X`. -/
def OTy.fixed (objs : Objs) : OTy → Bool
  | .base n => !(objs.lookup n).any (·.ovar)
  | .prod a b | .sum a b => a.fixed objs && b.fixed objs
  | .arr a | .set a => a.fixed objs
  | .mv _ => false
  | .fix F => F.fixed objs
def PF.fixed (objs : Objs) : {c : Bool} → PF OTy c → Bool
  | _, .one | _, .X _ => true
  | _, .const A => A.fixed objs
  | _, .sum f g _ | _, .prod f g _ => f.fixed objs && g.fixed objs
end

/-- `t` at the objects `A ⟶ B`: the cast is the equality `build` decided. -/
def at? {A B : Obj} (r : Res) : Except Err (Tm A B) :=
  match r with
  | ⟨A', B', t⟩ => if h : A' = A ∧ B' = B then pure (h.1 ▸ h.2 ▸ t) else internal dp "objects disagree"

/-- `r` at `A ⟶ B` as a closed term: the old index `false`, now `t.dem = false`, which the type no longer states.
    `den`: a term typed for its denotation only is never run, so what it reads whole (a universe `𝟙` of a theorem's
    object variable is on demand) needs no keys: the statement `R/∋` has the meaning `Tm.den` gives it. -/
def closed? {A B : Obj} (δ : Dem) (r : Res) : Except Err (Tm A B) := do
  let t ← at? dp (A := A) (B := B) r
  if !den && t.dem δ [] then internal dp "a term that needs keys where none are supplied" else pure t

/-- `𝟙` on the universe of `o`, or the error that `o` has none: a declared one's literal (`uniOf`), an unbounded
    number object's `𝟙` itself; else built from its parts, an object variable's being the universe its constant is
    given (`uniVar`). -/
def uniPart (δ : Dem) (o : OTy) (A : Obj) (dem : Bool := false) : Except Err (Option (Tm A A)) := do
  let rec fullUni : OTy → Bool
    | .base n => (objs.lookup n).any (·.fullUniverse)
    | .arr a | .set a => fullUni a
    | .prod a b | .sum a b => fullUni a && fullUni b
    | _ => false
  -- a product's universe is the product of its sides' (`Tm.prodUni`, below), never an `n · m`-row literal: its rows
  -- are the pairs of the sides' rows by `Tm.prodUni_den`, where a literal's are a check of every row
  if let some ⟨A', U⟩ := if o matches .prod .. then none else uniOf objs o then
    -- the one reader that forces the universe: a product past `crossMax` fails the definition that reads it
    let ⟨_, U⟩ ← U.get.mapError fun e => (⟨dp, .user e⟩ : Err)
    return ← if h : A' = A then pure (some (.uni (h ▸ U))) else internal dp "universe objects disagree"
  match (dependent := true) o, A with
  -- an object variable's universe is its constant's argument even where the call puts an unbounded object (`num`)
  | .base n, _ => match objs.lookup n with
    | some { uniVar := some k, .. } => pure (some (.var k))
    | some i => pure (if i.fullUniverse || i.num then some .id else none)
    | _ => pure none
  -- a theorem's object variable ranges over everything, so its arrays are all of `[a]`
  | .arr a, .arr _ | .set a, .set _ => pure (if fullUni a then some .id else none)
  | .prod a b, .prod A B => do
    let (some u, some v) := (← uniPart δ a A dem, ← uniPart δ b B dem) | pure none
    -- `⊤(u)` reads `u` whole, so a part on demand (an unbounded `𝟙`, or any part where `dem` asks) gives `u × v` on demand
    pure (some (if dem || u.dem δ [] || v.dem δ [] then u.prod v else u.prodUni v))
  | .sum a b, .sum A B => do
    let (some u, some v) := (← uniPart δ a A dem, ← uniPart δ b B dem) | pure none
    -- `ran(u inl)` hands the values in demand to `inl`'s range, where it cannot run; a part on demand (an unbounded
    -- `𝟙`) gives `dom(inl° u inl ∪ inr° v inr)`, which hands them to `inl°`'s domain, split by tag
    if dem || u.dem δ [] || v.dem δ [] then
      pure (some (.dom (B := .sum A B) (.join (.comp (B := A) (.conv .inl) (.comp (B := A) u .inl))
        (.comp (B := B) (.conv .inr) (.comp (B := B) v .inr)))))
    else pure (some (.join (.ran (.comp u .inl)) (.ran (.comp v .inr))))
  | _, _ => pure none

/-- `o` is an unbounded number object (`ObjInfo.num`): a declared one, or an object variable a call puts one at. -/
def unbounded (objs : Objs) : OTy → Bool
  | .base n => (objs.lookup n).any (·.num)
  | _ => false

/-- `o`'s universe is an initial segment `0…k` of ℕ (`ObjInfo.seg`). -/
def initSeg (objs : Objs) : OTy → Bool
  | .base n => (objs.lookup n).any (·.seg)
  | _ => false

/-- What a constant is built at per object variable (`Expand.once`'s `nb`): whether the call's object `o` is
    unbounded (`ObjInfo.num`) and whether its universe is an initial segment (`ObjInfo.seg`). -/
def numSeg (objs : Objs) (o : OTy) : Bool × Bool := (unbounded objs o, initSeg objs o)

/-- `uniPart`, or the error naming the whole object `o` that has no universe. `den`: a term typed for its
    denotation only (a theorem's statement, premise or step) is never run, so there `o` has `𝟙`, the universe a
    theorem's object variable has: a law cited at `[[N]]` reads its variable's `𝟙` there, as the step must. -/
def uniTm (δ : Dem) (p : Pos) (o : OTy) (A : Obj) (what : String) (dem : Bool := false) : Except Err (Tm A A) := do
  match ← uniPart objs dp δ (zonk mc o) A dem with
  | some t => pure t
  | none => if den then pure .id else throw ⟨p, s!"{what}: {zonk mc o} has no universe; compose a set of its elements before it (§a)"⟩

/-- Whether `n` is an object variable at the placeholder of a generic constant (`varObj`): it stands for the object of
    every use, so a node that would fix it to a number object is built so as to keep it a variable, or refused. -/
def phVar (n : OTy) : Bool :=
  match zonk mc n with
  | .base m => (objs.lookup m).any fun i => i.ovar && match i.obj with | .atom a => varAtoms.contains a | _ => false
  | _ => false

/-- The universe of a number object, for `succ`, the value verbs (`plus`, …), `≤`, `<`: a declared object's,
    or the one a constant is given for an object variable. -/
def numU (p : Pos) (o : OTy) (op : String) (ok : QAtomicType → Bool) :
    Except Err ((t : QAtomicType) × Tm (.atom t) (.atom t)) := do
  -- the row would fix a placeholder to a number object: refused, so `once` keeps that variable `.long` (else
  -- the row is built at `storeAtom`'s `i64` beside the placeholder's atom, and the composition fails as internal)
  if phVar objs mc o then throw ⟨p, s!"{op} on {zonk mc o}: an object variable its constant is generic over"⟩
  let (n, t) ← numObj objs mc p o op ok
  return ⟨t, ← declared n t⟩
where
  -- an object stored at another atom than `i64` is a declared number object, its universe `𝟙` (S1)
  -- an object no declaration lists (`litBase`) is stored at `i64` by `storeAtom` and is unbounded: its
  -- universe is `𝟙`, as a `num` object's
  declared (n : String) : (t : QAtomicType) → Except Err (Tm (.atom t) (.atom t))
    | .i64 => match objs.lookup n with
      | some { uni := some ⟨_, U⟩, .. } => pure (.uni (A := .long) U)
      | some { num := true, .. } => pure .id
      | some { uniVar := some k, obj := .atom .i64, .. } => pure (.var k)
      | none => pure .id
      | i => refuse n i
    | _ => match objs.lookup n with
      | some { num := true, .. } => pure .id
      | none => pure .id
      | i => refuse n i
  refuse {X : Type} (n : String) : Option ObjInfo → Except Err X
    | some { uniVar := some _, .. } => throw ⟨p, s!"{op} on {n}: a number object, which its constant is not generic over"⟩
    | _ => throw ⟨p, s!"{op} on {n}: no universe"⟩

/-- Whether `<`, `≤` at `n` run the row on `n`'s universe (`Tm.lt`, `Tm.leq`): at a base object, but not at a
    placeholder when the prelude's test is in scope (`test`), which keeps the constant generic over it (`Tm.cmpDef`
    instantiated at each use's object, `Tm.instObj`) where the row would fix it to a number object. -/
def rowOrd (n : OTy) (test : Bool) : Bool :=
  (match zonk mc n with | .base _ => true | _ => false) && !(test && phVar objs mc n)

/-- Whether the object `n` is the atom `sym`, whose ids are in insertion order and so have no order of their own. -/
def symObj (n : OTy) : Bool :=
  match zonk mc n with
  | .base nm => (objs.lookup nm).any (fun i => !i.fullUniverse && i.obj == .atom .sym)
  | _ => false

/-- `<`, `≤` (`op`) at the object `n` that is no atom: its object `B`, whose order is the row `cmpRelRow` at `B` (`Obj.lt`,
    `ordRelDen`), refused when an atom of `B` has no order code (`Obj.ascBad`, the one reader of it). -/
def ordObj (p : Pos) (op : String) (n : OTy) : Except Err Obj := do
  let B ← toObj objs mc dp n
  -- a placeholder stands for the object of each use, whose atoms it does not name
  if let some t := B.ascBad then unless phVar objs mc n do throw ⟨p, s!"{op} at {zonk mc n}: the atom {atomName t} has no order code"⟩
  pure B

/-- An order at `sym` is the order of the texts: with `r = rank(D)` (`rk`, built from the program's `dictionary D`)
    numbering each id by its text's position and `Q = P r` (`P` the set `asc` numbers; none, `Q = r`), `mk Q Q°` is
    `Q ≫ <(ran Q) ≫ Q°` for `<` (`≤` likewise) and `asc(ran Q) ≫ Q°` for `asc`: the ranks are ordered at `i64`.
    No kernel orders `sym` (`Tab.ordOp`); this composition of relations is its order. -/
def symOrd (δ : Dem) (p : Pos) (op : String) (P : Option Res)
    (mk : (Q : Tm (.atom .sym) (.atom .i64)) → Tm (.atom .i64) (.atom .sym) → (X : Obj) × Tm X (.atom .sym)) :
    Option Res → Except Err Res
  | none => throw ⟨p, s!"{op} on sym needs the dictionary: declare `dictionary D : S ⟶ [C]` before this definition"⟩
  | some ⟨A, B, r⟩ =>
    if h : A = .atom .sym ∧ B = .atom .i64 then
      match A, B, r, h with
      | _, _, r, ⟨rfl, rfl⟩ => do
        let Q ← match P with
          | none => pure r
          | some ⟨A', B', s⟩ =>
            if h' : A' = .atom .sym ∧ B' = .atom .sym then
              -- a term match: a `do` match refines no type unless it is the block's result (v4.33)
              (match A', B', s, h' with | _, _, s, ⟨rfl, rfl⟩ => pure (Tm.comp s r))
            else internal dp s!"the set of {op} is at {repr A'} ⟶ {repr B'}, not sym ⟶ sym"
        let ⟨X, t⟩ := mk Q (← (convTm δ [] Q).mapError (⟨p, .user ·⟩))
        pure ⟨X, .atom .sym, t⟩
    else internal dp s!"rank(D) is at {repr A} ⟶ {repr B}, not sym ⟶ i64"

/-- A pair test at the objects `A×B`. -/
def corAt(A B : Obj) : Cor → Except Err (Tm (.prod A B) (.prod A B))
  | ⟨A', B', c⟩ => if h : A' = A ∧ B' = B then pure (h.1 ▸ h.2 ▸ c) else internal dp "pair-test objects disagree"

/-- A built term read whole: closed as it is, or on demand run on the universe of its source `a`. -/
def closeRes (δ : Dem) (p : Pos) (a : OTy) (why : String) : Res → Except Err Res
  | ⟨A, B, t⟩ => if t.dem δ [] then return ⟨A, B, .comp (← uniTm objs mc dp den δ p a A why) t⟩ else pure ⟨A, B, t⟩

/-- The pair test of an order parameter at its object `B`,or the error naming the leaf that is not testable. -/
def paramOf (why : String) : Except Err Cor → Except Err ((B : Obj) × Tm (.prod B B) (.prod B B))
  | .ok ⟨A, B, c⟩ => if h : B = A then pure ⟨A, h ▸ c⟩ else internal dp s!"{why}'s order is not on one object"
  | .error e => throw ⟨e.pos,
    e.msg.map (s!"{why} runs its order on the pairs it compares, and the order is not testable on pairs (§a): " ++ ·)⟩

/-- `t` with each `Tm.cmpDef c U` at an atom `t` the row orders (`ordNum`), `c` a call of the prelude's `lt`/`le`
    (`cmpRow`'s constant), the row `Tm.lt U`/`Tm.leq U` run fused (`GenK.cmpRel`), call bodies included: a generic
    constant's order put at a number object (`callTm`). At an integer-stored atom the two mean the same
    (`Tm.cmpDef_lt_den` with `Tm.ltDef_den`, the `le` pair). -/
partial def Tm.cmpRows {A B : Obj} (r : Tm A B) : Tm A B :=
  match r with
  | .comp (.pair (@Tm.arg _ _ C D (.prim d) U) (.top _)) (.comp (.call _ n _ _ _) .outr) =>
    match A, (cmpOps.find? fun (o, _) => (cmpRow o).isDef n) with
    -- at f32/f64 this is the IEEE row, as a number object's `<` is today: whether it is `Obj.lt` there is open (Q2),
    -- so the float semantics stays the row's
    | .atom t, some (_, s) =>
      if h : t.ordNum.isSome ∧ d.sym == domRow.sym ∧ B = .atom t ∧ C = .atom t ∧ D = .atom t then
        let U' : Tm (.atom t) (.atom t) := cast (by rw [h.2.2.2.1, h.2.2.2.2]) U.cmpRows
        cast (by rw [h.2.2.1]) (if s then Tm.lt U' else Tm.leq U')
      else r.mapM (m := Id) (·.cmpRows)
    | _, _ => r.mapM (m := Id) (·.cmpRows)
  | .call ks c cv os b => .call ks c cv os b.cmpRows
  | _ => r.mapM (m := Id) (·.cmpRows)

/-- The call node of the constant `c` at `A ⟶ B`, its object variables at `us`: its body `t` and its converse's
    constant `cv` at their objects (`Tm.instObj` at its placeholders `ph`), `os` those of the variables it is generic over. A
    variable it is not generic over keeps its placeholder, so `σ` is the identity there. -/
def callTm (pos : Pos) (c : Lean.Name) (us : List (OTy × Bool × Bool)) (ks : List Nat) (ph : List Rel.QAtomicType)
    (t : Res) (cv : Option Lean.Name) (A B : Obj) : Except Err (Tm A B) := do
  -- a variable the constant is not generic over was built at `.long`: any other object is refused here, before the
  -- body is put at the call's objects, where it would not fit
  let σ ← us.zipIdx.mapM fun ((u, gen, _), k) => do
    if gen then return ← toObj objs mc dp u
    unless (← toObj objs mc dp u) == .long do
      throw ⟨pos, s!"`{c}`: an object variable is {zonk mc u} here; its constant is not generic over it, a number object"⟩
    pure ((varObj ph k).getD .long)
  let os := (σ.zip us).filterMap fun (o, _, gen, _) => if gen then some o else none
  let inst {X Y : Obj} : Res → Except Err (Tm X Y)
    | ⟨X₀, Y₀, b⟩ => do
      let b ← (b.instObj ph σ).mapError fun e => (⟨pos, s!"`{c}` at the objects of this call: {e}"⟩ : Err)
      if h : X₀.inst ph σ = X ∧ Y₀.inst ph σ = Y then pure (h.1 ▸ h.2 ▸ b.cmpRows)
      else internal dp s!"`{c}`'s body is not at the objects of its call"
  return .call ks c cv os (← inst t)

/-- The literal `ps` at `a ⟶ b`, a table; in the body of the generic definition `gd` an error is that use's. -/
def litRes (p : Pos) (a b : OTy) (ps : List (Tup × Tup)) (gd : Option String) : Except Err Res :=
  (needSize ps.length "literal rows" (fun _ => internal dp "literal rows") fun n => do
    let ⟨A, k⟩ ← litCol objs mc dp p n (zonk mc a) (ps.map (·.1))
    let ⟨B, v⟩ ← litCol objs mc dp p n (zonk mc b) (ps.map (·.2))
    pure ⟨A, B, .val ⟨n, k, v⟩⟩).mapError fun e => match gd with
      | some d => ⟨e.pos, e.msg.map (s!"`{d}` at the objects of this call: " ++ ·)⟩
      | none => e

/-- Each place `t` reads the variable `k` free, as that `var` node: a binder of `k` hides its scope, and a call's
    body is not entered (it reads only its own `ks`, `Code.args`), its arguments are. -/
partial def Tm.reads (k : Nat) : {A B : Obj} → Tm A B → List Res
  | A, B, t@(.var j) => if j == k then [⟨A, B, t⟩] else []
  | _, _, .mu j _ _ b | _, _, .hylo j _ b => if j == k then [] else b.reads k
  | _, _, .nu j S b => S.reads k ++ if j == k then [] else b.reads k
  | _, _, t => t.parts.flatMap fun ⟨_, _, c⟩ => c.reads k

/-- How often `t` reads the variable `k`, scoped as `Tm.reads`: a read under a fold, `μ`, `ν` or `hylo` counts 2, since
    those read their parts each round. A definition reading each parameter at most once is its expansion at a use
    (rule L, `doc/finished/def-call-cite.zh.typ` §4): copying the argument recomputes nothing. -/
partial def Tm.uses (k : Nat) : {A B : Obj} → Tm A B → Nat
  | _, _, .var j => if j == k then 1 else 0
  | _, _, .mu j _ _ b | _, _, .hylo j _ b => if j == k then 0 else 2 * b.uses k
  | _, _, .nu j S b => 2 * (S.uses k + if j == k then 0 else b.uses k)
  | _, _, .fold e S => 2 * (e.uses k + S.uses k)
  | _, _, .foldr e S => 2 * (e.uses k + S.uses k)
  | _, _, t => (t.parts.map fun ⟨_, _, c⟩ => c.uses k).sum

/-- Whether `t` orders by `<`, `≤` or `asc`, a call's body included: built at placeholders it holds the number order,
    which is no order of the texts at `sym` (`symOrd`). -/
partial def Tm.ordered : {A B : Obj} → Tm A B → Bool
  | _, _, .prim r => ([ascRow, iascRow] ++ cmpOps.map (cmpRow ·.1) ++ [cmpRelRow false, cmpRelRow true]).any (·.sym == r.sym)
  | _, _, .call _ _ _ _ b => b.ordered
  | _, _, t => t.parts.any fun ⟨_, _, c⟩ => c.ordered

/-- The call node of `c` given the body `t` and its arguments `rs`, bound to `ks`, one for one. A call's body sees
    only its `ks` (`Code.args`, `Tm.fv`), so each variable `t` reads beyond them (a universe of the enclosing
    constant, read by `callOf`'s body) is bound to itself, as an argument of its own; one read at two objects is
    refused. -/
def callNode (c : Lean.Name) (ks : List Nat) (rs : List Res) {A B : Obj} (t : Tm A B) :
    Except Err (Tm A B) := do
  let free := t.fv.eraseDups.filter (!ks.contains ·)
  let more ← free.mapM fun k => match t.reads k with
    | r@⟨X, Y, _⟩ :: rest => if rest.all fun ⟨X', Y', _⟩ => X' == X && Y' == Y then pure r
      else internal dp s!"`{c}`'s body reads the variable {k} at two objects"
    | [] => internal dp s!"`{c}`'s body has {k} free but reads it nowhere"
  pure <| (rs ++ more).foldl (fun f ⟨_, _, x⟩ => .arg f x) (Tm.call (ks ++ free) c none [] t)

mutual

/-- `Pre` to `Tm` at the solved objects. Every check here holds by `elabE`'s unification except the
    universes, whose absence is the error of §a. -/
def build (δ : Dem) : Pre → Except Err Res
  | .tm r none => pure r
  | .tm ⟨A, B, t⟩ (some c) => pure ⟨A, B, if calls then .call [] c none [] t else t⟩
  | .zero a b => return ⟨← toObj objs mc dp a, ← toObj objs mc dp b, .zero⟩
  | .id a => return ⟨_, _, .id (A := ← toObj objs mc dp a)⟩
  | .top p a b tgt => do
    let A ← toObj objs mc dp a; let B ← toObj objs mc dp b
    let V ← match tgt with
      | none => uniTm objs mc dp den δ p b B "⊤'s target"
      | some q => do closed? dp den δ (← build δ q)
    pure ⟨A, B, .top V⟩
  | .outl a b => return ⟨_, _, .outl (A := ← toObj objs mc dp a) (B := ← toObj objs mc dp b)⟩
  | .outr a b => return ⟨_, _, .outr (A := ← toObj objs mc dp a) (B := ← toObj objs mc dp b)⟩
  | .comp p q => do
    let ⟨A, B, t⟩ ← build δ p; let ⟨B', C, u⟩ ← build δ q
    -- `Λ(S) E(∋ X) = Λ(S X)` where `S`'s target `b` is fixed and flat (`Tm.fuseLam_den`); the composition elsewhere
    let fuse := match p.pick mc, q.pick mc with | .lam _, .lam (.comp (.mem _ b) _) => (zonk mc b).fixed objs | _, _ => false
    if h : B' = B then pure ⟨A, C, if fuse then Tm.fuseLam t (h ▸ u) else .comp t (h ▸ u)⟩ else internal dp s!"composition objects disagree: {repr A} ⟶ {repr B} then {repr B'} ⟶ {repr C}"
  -- `R°`: closed, conversed whole; on demand, pushed to the leaves (`convTm`); a leaf whose converse does not
  -- run on demand reads `R` whole on its source's universe
  | .conv (.close _ (.conv (.close _ q _ _)) _ _) => build δ q
  -- a call's converse is its expansion's, pushed to the leaves as below
  | .conv (.close pos (.callE _ _ _ _ alt _ _ _ _) a w) => build δ (.conv (.close pos alt a w))
  | .conv (.close pos q a _) => do
    -- leaves under the converse's `.comp`/`.join` are read on their own source's universe; a theorem's statement keeps its term
    let ⟨A, B, t⟩ ← if den then build δ q else buildLeaves δ pos q
    match convPre δ q t with
    -- the lazy converse of the whole `R` (a row with no converse row): nothing inside `R` bounds its source side,
    -- so it is read on its source's universe, the context still bounding its target
    | .ok (.conv t') =>
      if t.dem δ [] && !(Tm.conv t').dem δ [] then
        (fun U => ⟨B, A, .conv (.comp U t')⟩) <$>
          uniTm objs mc dp den δ pos a A "the lazy converse of a row, R° reads R on its source's universe"
      else pure ⟨B, A, .conv t'⟩
    | .ok u => pure ⟨B, A, u⟩
    | .error leaf => do
      let U ← uniTm objs mc dp den δ pos a A s!"the converse of {leaf} does not run on demand, so R° reads R whole"
      pure ⟨B, A, .conv (.comp U t)⟩
  -- closed, or a converse that runs on demand itself (`Tm.dem`: `inl°`, `inr°`, `α°`)
  | .conv p => do
    let r ← build δ p; let ⟨A, B, _⟩ := r; let t ← at? dp (A := A) (B := B) r
    if (Tm.conv t).dem δ [] then pure ⟨B, A, .conv t⟩ else pure ⟨B, A, .conv (← closed? dp den δ (A := A) (B := B) r)⟩
  -- a side that cannot run is tested on the pairs the other side gives (`test`)
  | .meet p q => match build δ p, build δ q with
    | .ok ⟨A, B, t⟩, .ok s => do let u ← at? dp (A := A) (B := B) s; pure ⟨A, B, .meet t u⟩
    | .error err, .ok ⟨A, B, s⟩ => match test δ p with
      | .ok c => do pure ⟨A, B, onPairs s (← corAt dp A B c)⟩
      | .error _ => throw err
    | .ok ⟨A, B, s⟩, .error err => match test δ q with
      | .ok c => do pure ⟨A, B, onPairs s (← corAt dp A B c)⟩
      | .error _ => throw err
    | .error err, .error _ => throw err
  | .join p q => do let ⟨A, B, t⟩ ← build δ p; let u ← at? dp (A := A) (B := B) (← build δ q); pure ⟨A, B, .join t u⟩
  | .diff p q => match build δ p, build δ q with
    | .ok ⟨A, B, t⟩, .ok s => do let u ← at? dp (A := A) (B := B) s; pure ⟨A, B, .diff t u⟩
    | .ok ⟨A, B, s⟩, .error err => match test δ q with
      | .ok c => do pure ⟨A, B, onPairs s (.diff .id (← corAt dp A B c))⟩
      | .error _ => throw err
    | .error err, _ => throw err
  | .dom p => do let ⟨A, _, t⟩ ← build δ p; pure ⟨A, A, .dom t⟩
  | .ran p => do let r ← build δ p; let ⟨A, B, _⟩ := r; pure ⟨B, B, .ran (← closed? dp den δ (A := A) (B := B) r)⟩
  | .ldiv pos p q b c => do
    let r ← build δ p; let s ← build δ q; let ⟨A, B, _⟩ := r; let ⟨_, C, _⟩ := s
    let R ← closed? dp den δ (A := A) (B := B) r; let S ← closed? dp den δ (A := A) (B := C) s
    pure ⟨B, C, .ldiv R S (← uniTm objs mc dp den δ pos b B "R\\S") (← uniTm objs mc dp den δ pos c C "R\\S")⟩
  | .rdiv pos p q a b => do
    let r ← build δ p; let s ← build δ q; let ⟨A, C, _⟩ := r; let ⟨B, _, _⟩ := s
    let R ← closed? dp den δ (A := A) (B := C) r; let S ← closed? dp den δ (A := B) (B := C) s
    pure ⟨A, B, .rdiv R S (← uniTm objs mc dp den δ pos a A "R/S") (← uniTm objs mc dp den δ pos b B "R/S")⟩
  | .pair p q => do
    let ⟨A, _, t⟩ ← build δ p; let s ← build δ q; let ⟨_, C, _⟩ := s
    let u ← at? dp (A := A) (B := C) s; pure ⟨A, _, .pair t u⟩
  -- `R×S ≜ ⟨π₁R,π₂S⟩` (`Tm.prod`); both operands closed on their sources, it runs closed on `dom R × dom S`, since
  -- the product object may have no universe of its own (`[A]×[A]`); otherwise on demand
  | .prod (.close pp p a w) (.close pq q b w') =>
    let onDemand : Except Err Res := do
      let ⟨A, B, t⟩ ← build δ p; let ⟨C, D, u⟩ ← build δ q; pure ⟨.prod A C, .prod B D, t.prod u⟩
    match build δ (.close pp p a w), build δ (.close pq q b w') with
    | .ok ⟨A, B, t⟩, .ok ⟨C, D, u⟩ =>
      if t.dem δ [] || u.dem δ [] then onDemand else pure ⟨.prod A C, .prod B D, .comp ((Tm.dom t).prodUni (.dom u)) (t.prod u)⟩
    | _, _ => onDemand
  | .prod p q => do
    let ⟨A, B, t⟩ ← build δ p; let ⟨C, D, u⟩ ← build δ q; pure ⟨.prod A C, .prod B D, t.prod u⟩
  | .power x body => do
    if !den then
      if let .ok ⟨A, B, f⟩ := build δ x then
        if f.isMap then
          return ⟨.set A, .set B, .comp (.prim elemsRow : Tm (.set A) (.arr A))
            (.comp (.lam (.comp .mem f)) (.prim setifyRow))⟩
    build δ body
  | .lam p => do let ⟨_, _, t⟩ ← build δ p; pure ⟨_, _, .lam t⟩
  | .nil a b => return ⟨_, _, .nil (A := ← toObj objs mc dp a) (B := ← toObj objs mc dp b)⟩
  -- `∋` by its source, settled by now (`settleMem`): at `P(B)` the relator's `elems ∋` (`elemsDen_memDen`)
  | .mem s b => do
    let B ← toObj objs mc dp b
    if zonk mc s matches .set _ then return ⟨.set B, B, .comp (.prim elemsRow (A := .set B) (B := .arr B)) .mem⟩
    return ⟨_, _, .mem (B := B)⟩
  | .inl a b => return ⟨_, _, .inl (A := ← toObj objs mc dp a) (B := ← toObj objs mc dp b)⟩
  | .inr a b => return ⟨_, _, .inr (A := ← toObj objs mc dp a) (B := ← toObj objs mc dp b)⟩
  -- `α` by its target, solved by now (`constant`): `fix F`'s constructor, else the array's `[nil, cons]`
  | .alpha t l => match zonk mc t, l with
    | .fix F, _ => do let F ← pfObjOf objs dp F; pure ⟨_, _, .alpha F rfl⟩
    | _, some l => build δ l
    | _, none => internal dp s!"α reads its target {zonk mc t}, which is no `fix F`"
  | .setOr s x y => if zonk mc s matches .set _ then build δ x else build δ y
  -- the row's objects are checked where `Expand.primE` fits its constant at them (`primsFit`, `node`). The one rule
  -- (tm-minimal §6, O3): a row needs a universe iff it has `num` variables; it runs as itself where each is unbounded,
  -- cut to the universes (`Prim.cut`) where each bounded one is `0…k` or an atom of `r.native`, and as its
  -- definition `q` elsewhere — `[−3,3,3] sum` on `−3…3` is `𝟘` by the definition, `3` by the cut (§4)
  | .prim r xs s t q => do
    -- O2: where a `num` variable stands for no atom of the row's, the definition runs, raising its own error
    if let some q' := q then if (Pre.prim r xs s t q).textAt objs mc then return ← build δ q'
    numCheck objs mc dp (.prim r xs s t q)
    -- an object whose canon order is not its value order (a float's bits, a symbol's bytes) is refused by name
    r.ord.forM fun v => do
      if let some o := (r.sig.2.2.varAt v (zonk mc t)).orElse fun _ => r.sig.2.1.varAt v (zonk mc s) then
        let ats := ", ".intercalate ((atomNames.filter (·.2.intOrd)).map (atomName ·.2))
        match zonk mc o with
        | .base n => match objs.lookup n with
          | some { obj := .atom a, ovar := false, .. } => unless a.intOrd do
              throw ⟨dp, s!"{r.sym}' position object {n} is an object of {atomName a}; {r.sym} orders positions of {ats}"⟩
          | _ => pure ()
        | o => throw ⟨dp, s!"{r.sym}' position object {o} is no atom; {r.sym} orders positions of {ats}"⟩
    let A ← toObj objs mc dp s; let B ← toObj objs mc dp t
    let row (_ : Unit) : Except Err Res :=
      (r.sig.1.zip xs.attach).foldlM (init := (⟨A, B, .prim r⟩ : Res)) fun ⟨A, B, f⟩ ((_, form), ⟨x, h⟩) => do
        have := List.sizeOf_lt_of_mem h
        if form == some true then let ⟨_, c⟩ ← param δ x; pure ⟨A, B, .arg f c⟩
        else let ⟨_, _, u⟩ ← build δ x; pure ⟨A, B, .arg f u⟩
    let some q := q | row ()
    -- each `num` variable at the object it stands for, read on either side of the signature (as `numsAt`)
    let us ← (r.num.filterMap fun (v, _) => ((r.sig.2.2.varAt v (zonk mc t)).orElse fun _ =>
      r.sig.2.1.varAt v (zonk mc s)).map (v, zonk mc ·)).mapM fun (v, o) => do
        let X ← toObj objs mc dp o
        let u ← uniPart objs dp δ o X
        -- an object variable with no universe may be called at a bounded object, where the uncut row is not `q`
        if u.isNone then if let .base n := o then if (objs.lookup n).any fun i => i.ovar && !i.num then
          throw ⟨dp, s!"{r.sym} at the object variable {n} needs its universe: its definition is cut to it (§4)"⟩
        pure (o, (⟨v, X, ·⟩ : Tm X X → String × (X : Obj) × Tm X X) <$> u,
          initSeg objs o || match X with | .atom a => r.native.contains a | _ => false)
    -- a variable at the placeholder of a generic constant (`varObj`) whose universe is read: the cut is not known
    -- before the call fixes its object, so the definition is built, generic over it (`Tm.instObj`); a node of it that
    -- fixes the object refuses there, and `once` keeps that variable a number object
    if us.any fun (o, u, _) => u.isSome && phVar objs mc o then return ← build δ q
    -- with no universe the row runs (its definition would need keys none supply)
    let some cut := us.filter (!unbounded objs ·.1) |>.mapM fun (_, u, cuts) => if cuts then u else none
      | if us.all (·.2.1.isSome) then build δ q else row ()
    let ⟨A, B, f⟩ ← row ()
    pure ⟨A, B, r.cut f cut⟩
  | .succ p n => do
    let (m, _) ← numObj objs mc p n "succ" (· == .i64)
    return ⟨_, _, Tm.cut1 succRow (← numU.declared objs p "succ" m .i64)⟩
  -- `max`/`min` at an ordered atom with no value step is the row too: `stepAt` reads it off the order (`pickAt`)
  | .arith p k n => do
    -- `1+N` where `k` runs at `1+i64` (`nulVerb`): the row at `1+i64` (`Tab.arithOp`) cut to the universe of `1+N`
    if let some m := nulPayload mc k n then
      let (_, t) ← numObj objs mc p m (Op.arith k).sym (arithOk k)
      let some (s, _) := arithOps.find? (·.2 == k) | internal dp s!"no row of arithOps has the verb {k}"
      let .sum u _ := zonk mc n | internal dp "nulPayload: not a sum"
      unless (match ← objOf objs dp u with | .one => true | _ => false) do
        throw ⟨p, s!"{(Op.arith k).sym} on {zonk mc n}: the left summand {u} is not the unit, so the sum is no nullable `1+N`"⟩
      unless t == .i64 do throw ⟨p, s!"{(Op.arith k).sym} on {zonk mc n}: only `1+i64` runs a verb on null, found {repr t}"⟩
      return ⟨_, _, Tm.cut2 (arithRow s) (← uniTm objs mc dp den δ p n (.opt .long) (Op.arith k).sym)⟩
    let ⟨_, U⟩ ← numU objs mc p n (Op.arith k).sym (arithOk k)
    let some (s, _) := arithOps.find? (·.2 == k) | internal dp s!"no row of arithOps has the verb {k}"
    return ⟨_, _, Tm.cut2 (arithRow s) U⟩
  | .leq p n rk df => do
    if symObj objs mc n then
      return ← symOrd dp δ p "≤" none (fun Q Qc => ⟨_, .comp Q (.comp (Tm.leq (t := .i64) (.ran Q)) Qc)⟩) (← (match rk with | none => pure none | some q => do pure (some (← build δ q))))
    if rowOrd objs mc n df.isSome then
      let ⟨t, U⟩ ← numU objs mc p n "≤" (·.ordNum.isSome); return ⟨_, _, Tm.leq U⟩
    let B ← ordObj objs mc dp p "≤" n
    -- on demand as at `<` below
    return ⟨B, B, .arg (.prim (cmpRelRow false)) (← uniTm objs mc dp den δ p n B "≤" true)⟩
  | .lt p n rk df => do
    if symObj objs mc n then
      return ← symOrd dp δ p "<" none (fun Q Qc => ⟨_, .comp Q (.comp (Tm.lt (t := .i64) (.ran Q)) Qc)⟩) (← (match rk with | none => pure none | some q => do pure (some (← build δ q))))
    if rowOrd objs mc n df.isSome then
      let ⟨t, U⟩ ← numU objs mc p n "<" (·.ordNum.isSome); return ⟨_, _, Tm.lt U⟩
    let B ← ordObj objs mc dp p "<" n
    -- the universe on demand: the row only bounds its sides, read off its operands (`GenK.cmpKey`), where a closed
    -- `Tm.prodUni` is the cross of the sides' universes (built closed: TestFrameStat 804 s, on demand 642 s)
    return ⟨B, B, .arg (.prim (cmpRelRow true)) (← uniTm objs mc dp den δ p n B "<" true)⟩
  -- `asc(P)` at `sym`: `asc(ran(P r)) (P r)°`, the set `P` through the ranks, numbered, and back through them
  | .ranked (.prim r [x] s t q) rk => do
    -- `iasc(c)` with `c` into `sym` is `iasc(c r)`: the ranks `r = rank(D)` are injective and in text order, so
    -- the grade and its ties are `c`'s at the order of the texts
    if r.sym == iascRow.sym then
      let ⟨A, B, c⟩ ← build δ x
      if hB : B = .atom .sym then
        let some ⟨S, K, rq⟩ ← (match rk with | none => pure none | some q => do pure (some (← build δ q)))
          | throw ⟨dp, "iasc on sym needs the dictionary: declare `dictionary D : S ⟶ [C]` before this definition"⟩
        if h : S = .atom .sym ∧ K = .atom .i64 then
          return (match S, K, rq, h with
            | _, _, rq, ⟨rfl, rfl⟩ => ⟨.long, A, .arg (.prim r) (Tm.comp (hB ▸ c) rq)⟩)
        else internal dp s!"rank(D) is at {repr S} ⟶ {repr K}, not sym ⟶ i64"
    if symObj objs mc t then
      -- `asc` numbers `dom P`, so `P` enters as `dom(P)`, whatever relation it is
      let ⟨A, _, P⟩ ← build δ x
      return ← symOrd dp δ dp "asc" (some ⟨A, A, .dom P⟩) (fun Q Qc => ⟨_, .comp (Tm.asc (.ran Q)) Qc⟩)
        (← (match rk with | none => pure none | some q => do pure (some (← build δ q))))
    build δ (.prim r [x] s t q)
  | .ranked q _ => build δ q
  | .fold true e s => do
    let r ← build δ e; let ⟨V, _, _⟩ := r
    match ← build δ s with
    | ⟨.prod E V', V'', S⟩ =>
      if h : V' = V ∧ V'' = V then
        pure ⟨.arr E, V, .foldr (← closed? dp den δ (A := V) (B := V) r) (h.1 ▸ (h.2 ▸ S : Tm (.prod E V') V) : Tm (.prod E V) V)⟩
      else internal dp "the fold's objects"
    | _ => internal dp "the fold's step"
  | .fold false e s => do
    let r ← build δ e; let ⟨V, _, _⟩ := r
    match ← build δ s with
    | ⟨.prod V' E, V'', S⟩ =>
      if h : V' = V ∧ V'' = V then
        pure ⟨.arr E, V, .fold (← closed? dp den δ (A := V) (B := V) r) (h.1 ▸ (h.2 ▸ S : Tm (.prod V' E) V) : Tm (.prod V E) V)⟩
      else internal dp "the fold's objects"
    | _ => internal dp "the fold's step"
  | .lit p a b ps gd => litRes objs mc dp p a b ps gd
  | .close p q a why => do closeRes objs mc dp den δ p a why (← build δ q)
  -- the children and the body run on the nodes in demand, no universe read
  | .hylo p k q a b => do
    let A ← toObj objs mc dp a; let B ← toObj objs mc dp b
    let t ← at? dp (A := A) (B := B) (← build (δ.bind k false) q)
    pure ⟨A, B, .hylo k s!"the coalgebra c at {p}" t⟩
  -- the bit is the binder's, read from `δ` (`Tm.dem`): a variable built closed must not be on demand there
  | .var _ k a b none =>
    if δ k then internal dp s!"variable {k} is closed in its form and on demand in δ"
    else return ⟨← toObj objs mc dp a, ← toObj objs mc dp b, .var k⟩
  | .var _ k a b (some false) => return ⟨← toObj objs mc dp a, ← toObj objs mc dp b, .var k⟩
  -- a parameter given a pair test δ runs nowhere; `test` reads it
  | .var pos _ _ _ (some true) =>
    throw ⟨pos, "this parameter is tested on the pairs it compares, not run: its argument is a pair test δ (§a)"⟩
  -- a constant that is a pair test δ runs nowhere; `test` calls it. A term typed for its denotation only is never
  -- run, so there the call is its expansion, as it is in the program defining the constant
  | .call pos c _ _ _ q _ _ _ _ _ _ true =>
    if den then build δ q
    else throw ⟨pos, s!"`{c}` is tested on the pairs it compares, not run: its constant is its pair test δ (§a)"⟩
  | .call pos c us xs ts q a b ks ph t cv false => do
    -- a variable whose object was open when the call was made (`callDef`) was built at `numSeg` (false, false); solved
    -- to another (unbounded, `0…k`), the constant chose its rows' forms (`.prim`) for another object, so the expansion runs
    if us.any fun (u, _, reads) => reads && !u.mvs.isEmpty && numSeg objs (zonk mc u) != (false, false) then
      return ← build δ q
    -- a variable whose universe the constant reads (`callArgs`) at an object with none (an array `[C]`): the constant
    -- does not serve this call, so the expansion runs, each row there choosing its form at the call's objects
    for (u, _, reads) in us do
      if reads then match ← uniPart objs dp δ (zonk mc u) (← toObj objs mc dp u) with
        | none => return ← build δ q
        -- the body reads this universe under the bit `once` built it with (`Once.uni`: on demand at an unbounded
        -- number object, `nb`); one given in the other form (a product with an unbounded part) does not serve
        | some U => if U.dem δ [] != (numSeg objs (zonk mc u)).1 then return ← build δ q
    -- a variable the constant is not generic over (built at `.long`) given another object: the constant does not
    -- serve this call, so the expansion runs at the call's objects, every number check at them (monomorphised)
    if us.any fun (u, gen, _) => !gen && (toObj objs mc dp u).toOption != some .long then return ← build δ q
    -- a body that orders, called at `sym`: the constant holds the number order (`Tm.instObj` refuses it there), so the
    -- expansion runs, where `symOrd` builds the order of the texts from the dictionary, or says it is missing
    if t.2.2.ordered && us.any fun (u, _, _) => (toObj objs mc dp u).toOption == some (.atom .sym) then return ← build δ q
    -- a body reading each parameter (the last `xs.length` of `ks`, `Once.binds`) at most once: copying an argument
    -- recomputes nothing, so the use is the expansion (rule L); for the denotation the call stays
    if !calls && !xs.isEmpty && (ks.drop (ks.length - xs.length)).all (t.2.2.uses · ≤ 1) then return ← build δ q
    -- the constant took a numeral at an object variable as the number; the expansion has it at the call's object
    q.lits.forM fun (p, a, b, ps, d) => if d.isSome then discard (litRes objs mc dp p a b ps d) else pure ()
    let A ← toObj objs mc dp a; let B ← toObj objs mc dp b
    pure ⟨A, B, ← callArgs δ pos c us xs ts (← callTm objs mc dp pos c us ks ph t cv A B)⟩
  -- each argument built once, the body with every parameter read on demand where an argument needs keys, else
  -- closed. The one refusal is an argument that does not build but tests (`R/S` outside a meet): the expansion puts
  -- it where the body tests it, so that use runs as the expansion; every other error is the call's, and propagates
  | .callE _ c ks xs alt cl od a b => do
    let A ← toObj objs mc dp a; let B ← toObj objs mc dp b
    -- a variable bound to itself in its pair-test δ form is passed as its pair test, as `callArgs` passes one; an
    -- argument's failure carries whether it is that refusal
    let args : Except (Err × Bool) (List Res) := xs.attach.mapM fun ⟨x, h⟩ => have := List.sizeOf_lt_of_mem h
      match x with
      | .var _ _ _ _ (some true) => match test δ x with
        | .ok ⟨A, B, t⟩ => pure (⟨.prod A B, .prod A B, t⟩ : Res)
        | .error e => throw (e, false)
      | _ => (build δ x).mapError fun e => (e, (test δ x).toBool)
    match args with
    | .error (_, true) => build δ alt
    | .error (e, false) => throw e
    | .ok rs => do
      -- only an argument given a variable of its own (`callOf`) takes the form chosen here
      let dem := (xs.zip rs).any fun (x, r) => !(x matches .var ..) && r.2.2.dem δ []
      -- `od` reads every parameter on demand; one whose argument is closed is read whole, as it is given: the body
      -- is built under the bit of each argument, so the call needs keys only where its expansion does
      let δ' := (ks.zip rs).foldr (fun (k, r) δ' => δ'.bind k (r.2.2.dem δ [])) δ
      let ⟨A', B', t⟩ ← if dem then build δ' od else build δ' cl
      -- a body reading each parameter at most once: copying an argument recomputes nothing, so the use is the
      -- expansion (rule L); its error is the use's
      if !ks.isEmpty && ks.all (t.uses · ≤ 1) then return ← build δ alt
      let u ← callNode dp (.mkSimple c) ks rs t
      if u.dem δ [] != t.dem δ' [] then internal dp s!"`{c}`'s call and its body differ in dem"
      if h : A' = A ∧ B' = B then pure ⟨A, B, h.1 ▸ h.2 ▸ u⟩
      else internal dp s!"`{c}`'s body is not at the objects of its call"
  -- the body read whole each round, on its source's universe when it needs keys
  | .fix p least k x S q a b => do
    let A ← toObj objs mc dp a; let B ← toObj objs mc dp b
    let why := s!"{if least then "μ" else "ν"}'s body is read whole each round"
    let δ' := δ.bind k false
    let body ← closed? dp den δ' (A := A) (B := B) (← closeRes objs mc dp den δ' p a why (← build δ' q))
    unless body.pol true k do
      -- `Tm.pol` answers a Bool and `Tm.var` holds no position, so the source term gives the first occurrence
      let some o := q.occ k | internal dp s!"{x} is not positive in {if least then "μ" else "ν"}{x} at {p} but does not occur"
      throw ⟨p, s!"{if least then "μ" else "ν"}{x} at {p.line}:{p.col}: {x} first occurs at {o.line}:{o.col}, and the " ++
        s!"body does not use {x} positively (it reads {x} on both sides, or holds it whole)"⟩
    if least then
      -- a chain from `𝟘` on universes of `n` and `m` elements stops within `n·m+1` rounds, so their `cap` never
      -- fails a monotonic body; an array object has no such bound, and `muCap` only guards termination
      let cap := match uniSize objs (zonk mc a), uniSize objs (zonk mc b) with
        | some n, some m => max muCap (n * m + 2)
        | _, _ => muCap
      pure ⟨A, B, .mu k s!"the μ at {p}" cap body⟩
    else match S with
      | some s => do
        let s ← closed? dp den δ' (A := A) (B := B) (← closeRes objs mc dp den δ' p a why (← build δ' s))
        pure ⟨A, B, .nu k s body⟩
      | none => internal dp "ν without its bound"
termination_by x => (sizeOf x, 0)

/-- The call `f` given, per object variable `u` of its constant, the universe of `u` where the constant reads it,
    then the arguments `xs`, each built (closed or run on demand) or, where `ts` says so, its pair test δ (`Form`). A
    variable the constant is not generic over is a number object (`.long`). -/
def callArgs (δ : Dem) (pos : Pos) (c : Lean.Name) (us : List (OTy × Bool × Bool)) (xs : List Pre) (ts : List Bool) {A B : Obj}
    (f : Tm A B) : Except Err (Tm A B) := do
  -- a variable it is not generic over is `.long` here (`callTm` refused any other)
  let f ← us.foldlM (init := f) fun f (u, _, reads) => do
    let U ← toObj objs mc dp u
    if reads then return .arg f (← uniTm objs mc dp den δ pos u U s!"`{c}`") else pure f
  xs.attach.zipIdx.foldlM (init := f) fun f (⟨x, h⟩, i) => do
    have : sizeOf x < sizeOf xs := List.sizeOf_lt_of_mem h
    if ts.getD i false then let ⟨_, _, t⟩ ← test δ x; return .arg f t
    let ⟨_, _, t⟩ ← build δ x; pure (.arg f t)
termination_by (sizeOf xs, 3)

/-- `build` of the body of a converse, each leaf that `convTm` conjugates lazily (`nil`, a row with no converse row, run on
    demand) read on its source's universe where it has one: `(RS)° = S°R°` pushes `°` to the leaves, and a leaf alone has
    no domain. A leaf with no universe is built as it is, so `build`'s error for it names the leaf. -/
def buildLeaves (δ : Dem) (pos : Pos) : Pre → Except Err Res
  | .comp p q => do
    let ⟨A, B, t⟩ ← buildLeaves δ pos p; let ⟨B', C, u⟩ ← buildLeaves δ pos q
    if h : B' = B then pure ⟨A, C, .comp t (h ▸ u)⟩ else internal dp s!"composition objects disagree: {repr A} ⟶ {repr B} then {repr B'} ⟶ {repr C}"
  | .join p q => do
    let ⟨A, B, t⟩ ← buildLeaves δ pos p; let u ← at? dp (A := A) (B := B) (← buildLeaves δ pos q); pure ⟨A, B, .join t u⟩
  | .nil a b => buildLeaf δ pos (.nil a b) a
  | .prim r xs s t q => if r.conv.isNone && r.dem matches .keys then buildLeaf δ pos (.prim r xs s t q) s else build δ (.prim r xs s t q)
  | p => build δ p
termination_by p => (sizeOf p, 4)

/-- `build` of the leaf `l` of a converse, read on the universe of its source `a` when `a` has one. -/
def buildLeaf (δ : Dem) (pos : Pos) (l : Pre) (a : OTy) : Except Err Res := do
  match ← uniPart objs dp δ (zonk mc a) (← toObj objs mc dp a) with
  | some _ => closeRes objs mc dp den δ pos a "the lazy converse of a row, R° reads R on its source's universe" (← build δ l)
  | none => build δ l
termination_by (sizeOf l, 3)

/-- `τ(R)`, the pair test δ of `R : A ⟶ B` (`Cor`), for `R` that cannot enumerate its targets: a term that
    builds is tested as `dom(π₂ ∩ π₁R)`; otherwise by its form — `R/S`, `R\S`, `frac`, `∼`, `−`, `∩`, `∪`, `°`,
    and a composite with a side that runs. The error is `p`'s own build δ error. -/
def test (δ : Dem) (p : Pre) : Except Err Cor :=
  match build δ p with
  | .ok ⟨A, B, t⟩ => pure ⟨A, B, pairTest t⟩
  | .error err => err.user <| match p with
    | .close _ q _ _ | .power _ q => test δ q
    | .callE _ _ _ _ alt _ _ _ _ => test δ alt
    -- a constant that is a pair test, `τ(c(…)) : A×B ⟶ A×B` (`once`)
    -- a parameter given a pair test δ (`Form`)
    | .var _ k a b (some true) => do pure ⟨← toObj objs mc dp a, ← toObj objs mc dp b, .var k⟩
    | .call pos c us xs ts _ a b ks ph t _ true => do
      let A ← toObj objs mc dp a; let B ← toObj objs mc dp b
      pure ⟨A, B, ← callArgs δ pos c us xs ts (← callTm objs mc dp pos c us ks ph t none (.prod A B) (.prod A B))⟩
    | .conv q => do let ⟨A, B, c⟩ ← test δ q; pure ⟨B, A, .comp swapTm (.comp c swapTm)⟩
    | .top _ a b none => do pure ⟨← toObj objs mc dp a, ← toObj objs mc dp b, .id⟩
    | .meet q r => do let c ← test δ q; let ⟨A, B, c₁⟩ := c; pure ⟨A, B, .meet c₁ (← corAt dp A B (← test δ r))⟩
    | .join q r => do let c ← test δ q; let ⟨A, B, c₁⟩ := c; pure ⟨A, B, .join c₁ (← corAt dp A B (← test δ r))⟩
    | .diff q r => do let c ← test δ q; let ⟨A, B, c₁⟩ := c; pure ⟨A, B, .diff c₁ (← corAt dp A B (← test δ r))⟩
    -- `τ(PT) = dom(⟨π₁P,π₂⟩τ(T))` with `P` run; `τ(TQ) = dom(⟨π₁,π₂Q°⟩τ(T))` with `Q°` run on demand
    | .comp q r => match build δ q with
      | .ok ⟨A, M, t⟩ => do
        let c ← test δ r; let ⟨_, B, _⟩ := c
        pure ⟨A, B, .dom (.comp (.pair (.comp .outl t) .outr) (← corAt dp M B c))⟩
      | .error _ => match build δ r with
        | .ok ⟨M, B, u⟩ => match convPre δ r u with
          | .ok v => do
            let c ← test δ q; let ⟨A, _, _⟩ := c
            pure ⟨A, B, .dom (.comp (.pair .outl (.comp .outr v)) (← corAt dp A M c))⟩
          | .error _ => throw err
        | .error _ => throw err
    -- `R/S`, `R : A ⟶ C` tested, `S : B ⟶ C` run on the `b`s
    | .rdiv _ (.close _ q _ _) (.close _ r _ _) _ _ => do
      let c ← test δ q; let ⟨A, C, _⟩ := c
      let ⟨B, _, s⟩ ← build δ r
      let s ← at? dp (A := B) (B := C) ⟨B, _, s⟩
      pure ⟨A, B, divTest (← corAt dp A C c) s⟩
    -- `R\S`, `R : A ⟶ B` with `R°` run on the `b`s, `S : A ⟶ C` tested: `τ = 𝟙 − dom(⟨π₁R°,π₂⟩(𝟙 − τ(S)))`
    | .ldiv _ (.close _ q _ _) (.close _ r _ _) _ _ => do
      let ⟨A, B, t⟩ ← build δ q
      match convPre δ q t with
      | .ok v => do
        let c ← test δ r; let ⟨_, C, _⟩ := c
        pure ⟨B, C, .diff .id (.dom (.comp (.pair (.comp .outl v) .outr) (.diff .id (← corAt dp A C c))))⟩
      | .error _ => throw err
    | _ => throw err
termination_by (sizeOf p, 1)

/-- The order (or coreflexive) parameter `Q : B ⟶ B` of `est front filter takewhile thinL merge`
    as its pair test `τ(Q)` (§a), which the operator runs on the pairs it compares: a closed `Q` and a `Q` that
    runs on demand alike, and any `Q` testable on pairs. `why` names the operator; the error names the leaf. -/
def param (δ : Dem) : Pre → Except Err ((B : Obj) × Tm (.prod B B) (.prod B B))
  | .close _ q _ why => paramOf dp why (test δ q)
  | q => paramOf dp "an operator" (test δ q)
termination_by p => (sizeOf p, 2)

end

end Build

end Rel.Lang
