import Rel.Lang.Test.Common

/-! The text checks of fixed points `μX : φ`, `νX : φ` (`trips`, `readsAll`, `errAt`): printed as read, and refused
    where the body is not monotonic in `X` or the rounds have no bound. They read the `rel_program` front end and go
    with it; the programs run in `Rel.Lang.Test.Fixpoints`, a `rel_module`, which cannot import that front end. -/

namespace Rel.Lang.Test

open Tab Rel.Lang Rel.Alg Rel

#eval trips ["νZ : R ∩ Z", "(μZ : 𝟙 ∪ (R Z)) S", "R° ∪ (νZ : R ∩ (S \\ (Z R)))", "⟨νZ : R ∩ Z, S⟩"]
-- postfix `*`, at the level of `°`: `R*` reads as the prelude's `star(R)` (`μX : 𝟙 ∪ R X`); `°` and `*` chain
-- either way
#eval readsAll [("R*", "star(R)"), ("R°*", "star(R°)"), ("R*°", "star(R)°"), ("R S*", "(R star(S))"),
  ("(R X')*", "star((R X'))")]
-- `*` is no name
#eval errAt "obj B = 0…1\n* : B ⟶ B ≜ 𝟙(B)\n" 0 "expected"
-- `X` under an operator not monotonic in its argument, or in an antitone place; `ν` with no bound
#eval errAt "obj B = 0…1\nf : B ⟶ B ≜ νX : ⊤(B,B) ∩ (Λ(X)∋)\n" 2
  "νX: X occurs under Λ at 2:30; Λ is not monotonic in its argument, so the fixed point need not exist"
#eval errAt "obj B = 0…1\nr : B ⟶ B ≜ {(0,1)}\nf : B ⟶ B ≜ μX : r ∪ X\\r\n" 3
  "μX: X occurs in the left operand of \\ at 3:22 (antitone); X must occur only in monotonic positions"
-- `X` under two antitone places reads positively to `Pre.polarity`, but `\`'s left operand is read on both sides
-- (`ldivDen`'s `∀` and `∃`), so `Tm.pol` refuses it
#eval errAt "obj B = 0…1\nr : B ⟶ B ≜ {(0,1)}\nf : B ⟶ B ≜ μX : r ∪ ((X\\r)\\r)\n" 3
  "μX at 3:13: X first occurs at 3:24, and the body does not use X positively (it reads X on both sides, or holds it whole)"
#eval errAt "obj B = 0…1\nr : B ⟶ B ≜ {(0,1)}\nf : B ⟶ B ≜ νX : r X\n" 3
  "νX needs a bound: write S ∩ φ with S not mentioning X (⊤(A,B) for the whole object)"
#eval errAt "obj X = {A,B,C}\nobj St = [X×X]\nLs(S : X ⟶ X) : X ⟶ X ≜ νZ : S ∩ Z\nf : St ⟶ X×X ≜ Ls(∋)\n" 3
  "νZ given a family is not liftable"
#eval errAt "obj B = 0…1\nνx : B ⟶ B ≜ 𝟙(B)\n" 2 "the name 'νx' reads as a fixed point"

end Rel.Lang.Test
