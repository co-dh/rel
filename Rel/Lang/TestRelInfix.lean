module public import Rel.Lang.RelCompile public meta import Rel.Lang.RelCompile public import Rel.Lang.GenSound public meta import Rel.Lang.GenSound @[expose] public section

set_option rel_compile.plan true

/-! A declared infix operator as plain Lean (`doc/rel-lean-subset.zh.typ` 其它语句), ported from `Test/Prelude`'s
    `infixes`: `_≼_(R, S) ≜ R ∩ S°` is the definition `«≼»` and a Lean `infixl` at `⊓`'s level. The old reader put
    `∪ ∩ ≼` at one level, left to right; Lean's `⊔` binds looser than `⊓`, so a mixed term is parenthesised as the
    old one read. -/

rel_module

namespace Rel.Lang.TestRelInfix
open Rel Rel.Prog

variable {A B : Obj}

/-- `obj N = 0…9` -/
abbrev N : Obj := Obj.long
def N.U : N ⟶ N := range 0 9

/-- `_≼_(R : A ⟶ B, S : B ⟶ A) : A ⟶ B ≜ R ∩ S°` -/
def «≼» (R : A ⟶ B) (S : B ⟶ A) : A ⟶ B := R ⊓ S°
@[inherit_doc] local infixl:69 " ≼ " => «≼»

/-- `print {(1,1),(2,2)}(≤ ≼ ≤)` -/
def p₁ : N ⟶ N := {(1, 1), (2, 2)} ≫ (leq N.U ≼ leq N.U)
/-- `print {(1,1)}(≤ ≼ ≤ ∪ <)` -/
def p₂ : N ⟶ N := {(1, 1)} ≫ ((leq N.U ≼ leq N.U) ⊔ «<» N.U)
/-- `print {(1,1)}(< ∪ 𝟙(N) ≼ ≤)` -/
def p₃ : N ⟶ N := {(1, 1)} ≫ (((«<» N.U) ⊔ 𝟙) ≼ leq N.U)

#rel_compile prog

-- by hand: `≤ ≼ ≤` is `≤ ∩ ≥`, so `𝟙`; with `∪ <` it is `≤`; `(< ∪ 𝟙) ≼ ≤` is `≤ ∩ ≥` again
#guard (prog.p₁.map Tab.toList).toOption == some [(1, 1), (2, 2)]
#guard (prog.p₂.map Tab.toList).toOption == some ((List.range 9).map fun i => (1, Int64.ofNat (i + 1)))
#guard (prog.p₃.map Tab.toList).toOption == some [(1, 1)]

end Rel.Lang.TestRelInfix
