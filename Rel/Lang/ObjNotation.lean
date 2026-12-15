module

public import Rel.Run.Core
public meta import Lean

/-! The postfix spellings of the objects `A.L`, `A.P`, `A.L⁺`, `A.N n`, `A.Bag` (B&dM's `L`, `P`, `L⁺`, `N`, `Bag`), below every module
    that states a formula about them, `Rel.Lang.Laws.*` and `Rel.Lang.Den` included; `Rel.Lang.Hom` marks the three abbrevs `@[rel law]`. -/

@[expose] public section

namespace Rel

/-- The list object `[A]`; the relator `Prog.L` is its action on relations, chosen by the argument's type. -/
abbrev Obj.L (A : Obj) : Obj := A.arr
/-- The power object `P(A)`. -/
abbrev Obj.P (A : Obj) : Obj := A.set
/-- `A.N n`, the `n`-tuples `Obj.vec n A`: B&dM's `N`, written postfix like `A.L⁺`. A declaration, not a `.N` token:
    a token `.N` would split every projection that starts with `N` (`(l).Nodup`), and dot notation covers `A.N n`. -/
abbrev Obj.N (A : Obj) (n : Nat) : Obj := A.vec n
/-- `A.Bag`, the bags `Obj.bag A`: B&dM's `Bag A` (p.256), the companion's `bag(A)`. -/
abbrev Obj.Bag (A : Obj) : Obj := A.bag
/-- `A.L⁺`, the nonempty lists `Obj.nonEmpty A`: B&dM's `L⁺`, written postfix as the book does. -/
syntax:max term:max ".L⁺" : term
macro_rules | `($x .L⁺) => `(Obj.nonEmpty $x)
/-- `a.L⁺` on an identifier: Lean's lexer reads `a.L` as one dotted identifier, so the notation above never sees it;
    this one takes the identifier's last component off with the `Name` reader, and refuses any other `x⁺`. -/
syntax:max (name := identPlus) ident noWs "⁺" : term
macro_rules
  | `($x:ident⁺) => match x.getId with
    | .str p "L" => if p.isAnonymous then Lean.Macro.throwUnsupported else `(Obj.nonEmpty $(Lean.mkIdentFrom x p))
    | _ => Lean.Macro.throwUnsupported

/-- The name an identifier or a chain of field projections on one (`A.L`) spells, read back by the macro above. -/
meta partial def dottedName : Lean.Syntax → Option Lean.Name
  | `($x:ident) => some x.getId
  | `($e.$f:ident) => (dottedName e).map (· ++ f.getId)
  | _ => none

/-- Prints `A.L⁺` with no space: on a dotted name as the one identifier `A.L` then `⁺`, which the macro reads back. -/
@[app_unexpander Obj.nonEmpty] meta def unexpandNonEmpty : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => match dottedName x with
    | some n => pure (Lean.mkNode ``identPlus #[Lean.mkIdentFrom x (n.str "L"), Lean.mkAtom "⁺"])
    | none => `($x .L⁺)
  | _ => throw ()

/-- Prints `Obj.vec n A` as `A.N n`, the spelling `Obj.N` above elaborates back to the same term (an abbrev). -/
@[app_unexpander Obj.vec] meta def unexpandVec : Lean.PrettyPrinter.Unexpander
  | `($_ $n $x) => match dottedName x with
    | some m => `($(Lean.mkIdentFrom x (m.str "N")) $n)
    | none => pure (Lean.Syntax.mkApp ⟨(Lean.mkNode ``Lean.Parser.Term.proj #[x, Lean.mkAtom ".", Lean.mkIdent `N]).raw⟩ #[n])
  | _ => throw ()

/-- Prints `Obj.bag A` as `A.Bag`, the spelling `Obj.Bag` above elaborates back to the same term (an abbrev). -/
@[app_unexpander Obj.bag] meta def unexpandBag : Lean.PrettyPrinter.Unexpander
  | `($_ $x) => match dottedName x with
    | some m => pure (Lean.mkIdentFrom x (m.str "Bag"))
    | none => pure (Lean.mkNode ``Lean.Parser.Term.proj #[x, Lean.mkAtom ".", Lean.mkIdent `Bag])
  | _ => throw ()

/-- info: fun A => (A.Bag, A.Bag, A.L.Bag, (A.N 2).Bag) : Obj → Obj × Obj × Obj × Obj -/
#guard_msgs in #check fun (A : Obj) => (Obj.bag A, A.Bag, Obj.bag A.L, Obj.bag (A.N 2))

/-- info: fun A n => (A.N n, A.L⁺, A.L.L⁺, (A.N n).L⁺) : Obj → ℕ → Obj × Obj × Obj × Obj -/
#guard_msgs in #check fun (A : Obj) (n : Nat) => (A.N n, A.L⁺, A.L.L⁺, (A.N n).L⁺)

/-- info: fun A f n => (A.N n, A.L.N 3, (f n).N n, A.L⁺.N n) : Obj → (ℕ → Obj) → ℕ → Obj × Obj × Obj × Obj -/
#guard_msgs in #check fun (A : Obj) (f : Nat → Obj) (n : Nat) => (Obj.vec n A, Obj.vec 3 A.L, Obj.vec n (f n), Obj.vec n A.L⁺)

end Rel
