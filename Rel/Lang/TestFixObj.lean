import Rel.Programs.Prelude
import Rel.Lang.Laws.EstPoly
import Rel.Programs.ListFix
import Rel.Lang.Laws.AopA5_7

/-! FIXF-8a: a parametric object `obj G(X) = 1 + X×A×X` is a `PF` with numbered positions. `G(B)` is an object,
    `G(R)` its relator (`PF.map`), `μ(G)` the initial algebra (`Obj.fix`); `fix` of a position under `[ ]` is
    refused naming the position. LF-6a: `μ(G)` of a chain (every row at most one `X`) with a payload is a list view
    (`1+A×X`, `1+X×A`, `A+A×X`: object `[A]`); any other such chain is refused. -/

namespace Rel.Lang.TestFixObj

-- `inr` is natural for `G(r)`: `inr G(r) = (r×𝟙×r) inr`, the `X×A×X` summand of `PF.map` (`inl° 𝟙 inl ∪ inr° ⟨π₁r, π₂⟩ inr`)
open Rel.Programs.prelude in
rel_program fixObj where
    obj N = 0…2
    obj A = {a1,a2}
    obj G(X) = 1 + (X×A×X)
    obj T = μ(G)
    r : N ⟶ N ≜ {(0,1),(0,2)}
    t : T ⟶ T ≜ 𝟙
    test inr G(r) = (r × 𝟙 × r) inr

/-- error: line 28, col 21: μ(H): the position X is under [ ], a composite with the list functor T, which is no PF node; the position must be bare -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixObjList where
    obj H(X) = 1 + [X]
    obj U = μ(H)
    idU : U ⟶ U ≜ 𝟙

-- LF-6: a chain without a payload (the naturals) is no list and stays
open Rel.Programs.prelude in
rel_program fixNat where
    obj G(X) = 1 + X
    obj T = μ(G)
    idT : T ⟶ T ≜ 𝟙

-- LF-6a (design H): the three list forms are accepted
open Rel.Programs.prelude in
rel_program fixListL where
    obj A = {a1,a2}
    obj G(X) = 1 + (A×X)
    obj T = μ(G)
    idT : T ⟶ T ≜ 𝟙

open Rel.Programs.prelude in
rel_program fixListR where
    obj A = {a1,a2}
    obj G(X) = 1 + (X×A)
    obj T = μ(G)
    idT : T ⟶ T ≜ 𝟙

open Rel.Programs.prelude in
rel_program fixListNE where
    obj A = {a1,a2}
    obj G(X) = A + (A×X)
    obj T = μ(G)
    idT : T ⟶ T ≜ 𝟙

/-- error: line 67, col 15: μ(…): a chain with a payload is a list; the accepted forms are 1 + A×X and 1 + X×A (the list [A]) and A + A×X (the non-empty list) -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixListBad where
    obj A = {a1,a2}
    obj G(X) = (A×X) + 1
    obj T = μ(G)
    idT : T ⟶ T ≜ 𝟙

-- LF-6b: `⦇h⦈` reads its algebra from the declared view: one text, the array `[1 2 3]`, the two results of §2.2
open Rel.Programs.prelude in
rel_program fixFold where
    obj N = 0…9
    obj K = {a}
    obj L(A, X) = 1 + (A×X)
    obj R(A, X) = 1 + (X×A)
    obj NE(A, X) = A + (A×X)
    x : K ⟶ [N] ≜ {(a,1 2 3)}
    sR : μ(L(N)) ⟶ N ≜ ⦇{(∗,0)}, π₁⦈
    sL : μ(R(N)) ⟶ N ≜ ⦇{(∗,0)}, π₁⦈
    s1 : μ(NE(N)) ⟶ N ≜ ⦇𝟙, π₁⦈
    test x sR = {(a,1)}
    test x sL = {(a,0)}
    test x s1 = {(a,1)}
    test x s1 = x fold1(𝟙, π₁)
    test x 𝟙 sR = x sR
    test nil s1 = 𝟘

/-- error: line 95, col 5: `s` is declared μ(L(N)) ⟶ N, but its body is [A] ⟶ N -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixFoldBare where
    obj N = 0…9
    obj L(A, X) = 1 + (A×X)
    s : μ(L(N)) ⟶ N ≜ ⦇{(∗,0)}, π₁⦈ 𝟙

/-- error: line 103, col 25: ⦇h⦈ʳ on a declared μ(…): the declaration fixes the fold; write ⦇h⦈ -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program fixFoldRight where
    obj N = 0…9
    obj L(A, X) = 1 + (A×X)
    sR' : μ(L(N)) ⟶ N ≜ ⦇{(∗,0)}, π₁⦈ʳ

-- LF-6c: `α` at a declared view is the tree `[nil, cons]`, `[nil, snoc]`, `[τ, (𝟙×ne) cons]`; `α° α` elaborates in each view
-- (§2.5: `𝟙` on the lists, `ne` on the non-empty ones). The converse's leaves (`nil°`, `τ°`) are closed with their
-- source's universe (`closeLeaves`), so the values run: on a list `x`, `x α° α = x`, on a `ne` list it is `x ne`.
open Rel.Programs.prelude in
rel_program fixAlpha where
    obj N = 0…2
    obj L(A, X) = 1 + (A×X)
    obj R(A, X) = 1 + (X×A)
    obj NE(A, X) = A + (A×X)
    obj TL = μ(L(N))
    obj TR = μ(R(N))
    obj TN = μ(NE(N))
    aL : TL ⟶ TL ≜ α(L(N,TL), TL)° α(L(N,TL), TL)
    aR : TR ⟶ TR ≜ α(R(N,TR), TR)° α(R(N,TR), TR)
    aN : TN ⟶ TN ≜ α(NE(N,TN), TN)° α(NE(N,TN), TN)
    obj K = {a,b,c}
    x : K ⟶ [N] ≜ {(a,1 2)} ∪ ({(b,∗)} nil) ∪ ({(c,2)} τ)
    test x aL = x
    test x aR = x
    test x aN = x ne

-- FIXF-10a: `α` at a non-list `fix F` runs on the Lean path (`Tab.alpha`): the naturals' successor, one tree per row
open Rel.Programs.prelude in
rel_program fixAlphaNat where
    obj N(X) = 1 + X
    obj T = μ(N)
    obj K = {a}
    zero : K ⟶ T ≜ {(a,∗)} inl α(N(T), T)

-- architecture §7: a definition of a parametric object's name is its relator. `P(A) = [A]` is no PF; its relator is
-- the Egli-Milner one, which relates `[0 1]` to `[2]`, lists of different lengths no list map relates
open Rel.Programs.prelude in
rel_program objRelator where
    obj N = 0…2
    obj P(A) = [A]
    P(S : B ⟶ C) : P(B) ⟶ P(C) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°
    obj K = {a}
    x : K ⟶ P(N) ≜ {(a,[0 1])}
    y : K ⟶ P(N) ≜ {(a,[2])}
    test x° y ∩ P(≤) = x° y
    theorem pComp(R : B ⟶ C, S : C ⟶ D) : P(R S) = P(R) P(S) by Rel.Lang.Tm.pComp_den
    theorem pMono(R : B ⟶ C, S : B ⟶ C) if R ⊑ S then P(R) ⊑ P(S) by Rel.Lang.Tm.pMono_den
    theorem pConv(R : B ⟶ C) : P(R°) = P(R)° by Rel.Lang.Tm.pConv_den
    theorem pCanon : ran(setify) P(𝟙) ran(setify) = ran(setify) by Rel.Lang.Tm.pCanon_den
    theorem pEntire : 𝟙 ⊑ setify setify° by Rel.Lang.Tm.pEntire_den
    theorem pClass : setify ⊑ P(𝟙) by Rel.Lang.Tm.pClass_den

-- rule L (doc/def-call-cite.zh.typ §4): a body reading each parameter at most once is its expansion at a use, so `N(R S)`
-- is `L(R S)`: a `by` lemma stated on the list map (a), a law cited without arguments (b) and `⊑` inside `N( )` (c)
-- all pass; a read under a fold counts 2
#guard (((Tm.prim mapRow : Tm (.arr .long) (.arr .long)).arg (Tm.var 2 : Tm .long .long)).uses 2) == 1
#guard ((Tm.pBody (Tm.var 2 : Tm .long .long) (.var 2)).uses 2) == 2
#guard ((Tm.fold (Tm.id : Tm .long .long) (Tm.var 2 : Tm (.prod .long .long) .long)).uses 2) == 2

theorem Tm.meetLe_den (ρ : Val) :
    Core.Rel.le (Tm.den ρ ((Tm.var 0 : Tm A B).meet (Tm.var 1))) (Tm.den ρ (Tm.var 0 : Tm A B)) :=
  Core.Rel.inter_le_left _ _

open Rel.Programs.prelude Rel.Programs.listFix in
rel_program defCallCite where
    obj N(A) = [A]
    N(S : A ⟶ B) : N(A) ⟶ N(B) ≜ L(S)
    theorem nComp(R : A ⟶ B, S : B ⟶ D) : N(R S) = N(R) N(S) by Rel.Lang.Tm.nComp_den
    theorem nMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then N(R) ⊑ N(S) by Rel.Lang.Tm.nMono_den
    theorem nConv(R : A ⟶ B) : N(R°) = N(R)° by Rel.Lang.Tm.nConv_den
    theorem nId : N(𝟙) = 𝟙 by Rel.Lang.Tm.nId_den
    theorem nFuse(R : A ⟶ B, S : B ⟶ D) : N(R) N(S) = N(R S) by Rel.Lang.Tm.Fcomp_den
    theorem meetLe(R : A ⟶ B, S : A ⟶ B) : R ∩ S ⊑ R by Rel.Lang.TestFixObj.Tm.meetLe_den
    theorem nUnder(R : A ⟶ B, S : A ⟶ B) : N(R ∩ S) ⊑ N(R) := calc
      N(R ∩ S)
        ⊑ := meetLe(R, S)
      N(R)
    theorem nStep(R : A ⟶ B, S : B ⟶ D) : N(R) N(S) = N(R S) := calc
      N(R) N(S)
        = := Fcomp
      N(R S)
    -- the premise `R ∩ S ⊑ R` of the citation is the row `meetLe` at its own parameters, which the match assigns:
    -- here `R`, `S` are the caller's variables 1, 0, not `meetLe`'s 0, 1
    theorem nMeet(S : A ⟶ B, R : A ⟶ B) : N(R ∩ S) ⊑ N(R) := calc
      N(R ∩ S)
        ⊑ := nMono(R ∩ S, R)
      N(R)
    -- a compound argument `N(S)` and a `𝟙`: the premises of `slides` are the rows `upN` and `idN`, stated at the
    -- citation's objects `Obj.inst ts [N(A), …] A'` where the rows read the caller's `N(A)` (`objNorm`)
    theorem slides(Ta : A ⟶ A', Tb : B ⟶ B', X : A' ⟶ B', Y : A' ⟶ B', X' : A ⟶ B, Y' : A ⟶ B) if Ta X ⊑ X' Tb, Ta Y ⊑ Y' Tb then Ta (X ∪ Y) ⊑ (X' ∪ Y') Tb by Rel.Lang.Tm.union_slides_den
    theorem idComm(R : A ⟶ B) : R 𝟙 = 𝟙 R by Rel.Lang.Tm.idComm_den
    theorem upN(S : A ⟶ B) : N(S) up ⊑ up N(S) := calc
      N(S) up
        ⊑ := upLax(S)
      up N(S)
    -- a decoy sibling of `upN`'s shape: the premise `N(S) up ⊑ up N(S)` of `slides` tries it first and must refuse it
    theorem downN(S : A ⟶ B) : N(S) down ⊑ down N(S) := calc
      N(S) down
        ⊑ := downLax(S)
      down N(S)
    theorem idN(S : A ⟶ B) : N(S) 𝟙 ⊑ 𝟙 N(S) := calc
      N(S) 𝟙
        = := idComm(N(S))
      𝟙 N(S)
    theorem upIdN(S : A ⟶ B) : N(S) (up ∪ 𝟙) ⊑ (up ∪ 𝟙) N(S) := calc
      N(S) (up ∪ 𝟙)
        ⊑ := slides(N(S), N(S), up, 𝟙, up, 𝟙)
      (up ∪ 𝟙) N(S)
    -- the argument `inl` names a second summand no side does (the law rewrites a part, `N(T)` outside): the
    -- citation chooses it, a metavariable the match assigns, not the placeholder of an object variable
    theorem nInl(R : A ⟶ B, T : B + D ⟶ E) : N(R) N(inl) N(T) = N(R inl) N(T) := calc
      N(R) N(inl) N(T)
        = := nFuse(R, inl)
      N(R inl) N(T)
    -- a law's `X°` at `X := R S ∪ T` reads the whole relation conversed, a row's `S° R° ∪ T°` the converse pushed
    -- to the leaves: one relation once `denSimp` pushes `°` through `;` and `∪`
    theorem nConvComp(R : A ⟶ B, S : B ⟶ D, T : A ⟶ D) : N(S° R° ∪ T°) = N(R S ∪ T)° := calc
      N(S° R° ∪ T°)
        = := nConv(R S ∪ T)
      N(R S ∪ T)°

-- `Sq` reads `S` twice, so its use stays a call, and `⊑` does not pass through it
/-- error: line 231, col 5: sqUnder: step at line 234, col 7: Rel.Lang.TestFixObj.defCallTwice.proof.meetLe proves (Tm.den ((ρ.bind 0 (Tm.den ρ (Tm.var 0))).bind 1 (Tm.den ρ (Tm.var 1))) ((Tm.var 0).meet (Tm.var 1))).le
  (Tm.den ((ρ.bind 0 (Tm.den ρ (Tm.var 0))).bind 1 (Tm.den ρ (Tm.var 1))) (Tm.var 0)), not (Tm.den ρ ((Tm.call [2] `Sq none [] ((Tm.var 2).comp (Tm.var 2))).arg ((Tm.var 0).meet (Tm.var 1)))).le
  (Tm.den ρ ((Tm.var 0).comp (Tm.var 0))); no part of the step is the cited law (1/2 factors, 0 contexts:[]) -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program defCallTwice where
    obj K = {a}
    Sq(S : K ⟶ K) : K ⟶ K ≜ S S
    theorem meetLe(R : K ⟶ K, S : K ⟶ K) : R ∩ S ⊑ R by Rel.Lang.TestFixObj.Tm.meetLe_den
    theorem sqUnder(R : K ⟶ K, S : K ⟶ K) : Sq(R ∩ S) ⊑ Sq(R) := calc
      Sq(R ∩ S)
        ⊑ := meetLe(R, S)
      Sq(R)

-- architecture §7: without its converse row and its canonical row (iii) the definition is no relator; `nil ⊑ P(𝟙)`
-- would be a vacuous (iii), `[0] {P(𝟙)} []` being false, so rows (i) and (ii) at `setify` do not stand in for it
/-- error: line 243, col 5: `P` is the relator of `obj P` only with its laws (AOP §5.1) proved, and no theorem row states `P(R°) = P(R)°`; `P(𝟙) = 𝟙`, or on the canonical values of a definition `c` the three rows `c ⊑ P(𝟙)`, `ran(c) P(𝟙) ran(c) = ran(c)` and `𝟙 ⊑ c c°`: add each as `theorem <name>(…) : … by <lemma>` -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program objRelatorLaws where
    obj P(A) = [A]
    P(S : B ⟶ C) : P(B) ⟶ P(C) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°
    theorem pComp(R : B ⟶ C, S : C ⟶ D) : P(R S) = P(R) P(S) by Rel.Lang.Tm.pComp_den
    theorem pMono(R : B ⟶ C, S : B ⟶ C) if R ⊑ S then P(R) ⊑ P(S) by Rel.Lang.Tm.pMono_den
    theorem pCanon : ran(setify) P(𝟙) ran(setify) = ran(setify) by Rel.Lang.Tm.pCanon_den
    theorem pEntire : 𝟙 ⊑ setify setify° by Rel.Lang.Tm.pEntire_den

/-- error: line 254, col 5: `P` at line 254 is the relator of `obj P` at line 253: its type is [B] ⟶ C, and the relator of its parameters' types is P(B) ⟶ P(C) -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program objRelatorType where
    obj P(A) = [A]
    P(S : B ⟶ C) : [B] ⟶ C ≜ ∋ S

end Rel.Lang.TestFixObj
