import Rel.Programs.Prelude
import Rel.Lang.Laws.EstPoly
import Rel.Programs.ListFix
import Rel.Lang.Laws.AopA5_7

/-! FIXF-8a: a parametric object `obj G(X) = 1 + X×A×X` is a `PF` with numbered positions. `G(B)` is an object,
    `G(R)` its relator (`PF.map`), `μ(G)` the initial algebra (`Obj.fix`); `fix` of a position under `[ ]` is
    refused naming the position. LF-6a: `μ(G)` of a chain (every row at most one `X`) with a payload is a list view
    (`1+A×X`, `1+X×A`, object `[A]`; `A+A×X`: object `L⁺(A)`); any other such chain is refused. -/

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
    test x toNonEmpty s1 = {(a,1)}
    test x toNonEmpty s1 = x fold1(𝟙, π₁)
    test x 𝟙 sR = x sR
    test nil toNonEmpty s1 = 𝟘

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

-- LF-6c: `α` at a declared view is the tree `[nil, cons]`, `[nil, snoc]`, at `L⁺(A)` the row `α`; `α° α` elaborates in each
-- view. The converse's leaves (`nil°`) are closed with their source's universe (`closeLeaves`), so on a list `x`,
-- `x α° α = x`, and at `L⁺(A)` on the non-empty lists of `x`.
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
    x : K ⟶ [N] ≜ {(a,1 2)} ∪ ({(b,∗)} nil) ∪ {(c,[2])}
    test x aL = x
    test x aR = x
    test x toNonEmpty aN toList = {(a,1 2), (c,[2])}

-- FIXF-10a: `α` at a non-list `fix F` runs on the Lean path (`Tab.alpha`): the naturals' successor, one tree per row
open Rel.Programs.prelude in
rel_program fixAlphaNat where
    obj N(X) = 1 + X
    obj T = μ(N)
    obj K = {a}
    zero : K ⟶ T ≜ {(a,∗)} inl α(N(T), T)

-- The Egli-Milner relator on finite sets relates {0,1} to {2} along ≤.
-- Its identity is equality of sets.
open Rel.Programs.prelude in
rel_program objRelator where
    obj N = 0…2
    P(S : B ⟶ C) : P(B) ⟶ P(C) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°
    obj K = {a}
    x : K ⟶ P(N) ≜ {(a,{0,1})}
    y : K ⟶ P(N) ≜ {(a,{2})}
    test x° y ∩ P(≤) = x° y
    theorem pComp(R : B ⟶ C, S : C ⟶ D) : P(R S) = P(R) P(S) by Rel.Lang.Tm.pComp_den
    theorem pMono(R : B ⟶ C, S : B ⟶ C) if R ⊑ S then P(R) ⊑ P(S) by Rel.Lang.Tm.pMono_den
    theorem pConv(R : B ⟶ C) : P(R°) = P(R)° by Rel.Lang.Tm.pConv_den
    theorem pId : P(𝟙) = 𝟙 by Rel.Lang.Tm.pId_den

-- rule L (doc/finished/def-call-cite.zh.typ §4): a body reading each parameter at most once is its expansion at a use, so `N(R S)`
-- is `L(R S)`: a `by` lemma stated on the list map (a), a law cited without arguments (b) and `⊑` inside `N( )` (c)
-- all pass; a read under a fold counts 2
#guard (((Tm.prim mapRow : Tm (.arr .long) (.arr .long)).arg (Tm.var 2 : Tm .long .long)).uses 2) == 1
#guard ((Tm.pBody (Tm.var 2 : Tm .long .long) (.var 2)).uses 2) == 2
#guard ((Tm.fold (Tm.id : Tm .long .long) (Tm.var 2 : Tm (.prod .long .long) .long)).uses 2) == 2

theorem Tm.meetLe_den (ρ : Val) :
    LE.le (Tm.den ρ ((Tm.var 0 : Tm A B).meet (Tm.var 1))) (Tm.den ρ (Tm.var 0 : Tm A B)) :=
  inf_le_left

open Rel.Programs.prelude Rel.Programs.listFix in
rel_program defCallCite where
    obj N(A) = [A]
    N(S : A ⟶ B) : N(A) ⟶ N(B) ≜ L(S)
    theorem nFuse(R : A ⟶ B, S : B ⟶ D) : N(R) N(S) = N(R S) by Rel.Lang.Tm.Fcomp_den
    theorem meetLe(R : A ⟶ B, S : A ⟶ B) : R ∩ S ⊑ R by Rel.Lang.TestFixObj.Tm.meetLe_den
    lean theorem nUnder' {A B : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel A.El B.El) : LE.le (α := _root_.Rel (List A.El) (List B.El)) (Core.listRelator.map (R0 ⊓ R1) : _root_.Rel (Core.listRelator.F A.El) (Core.listRelator.F B.El)) (Core.listRelator.map R0) := calc
        (Core.listRelator.map (R0 ⊓ R1) : _root_.Rel (List A.El) (List B.El))
        _ ≤ (Core.listRelator.map R0 : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (defCallCite.meetLe.rel (A := A) (B := B) R0 R1)
    lean theorem nStep' {A B D : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel B.El D.El) : Eq (α := _root_.Rel (List A.El) (List D.El)) (Relation.Comp (β := List B.El) (Core.listRelator.map R0) (Core.listRelator.map R1) : List A.El → List D.El → Prop) (Core.listRelator.map (Relation.Comp R0 R1) : _root_.Rel (Core.listRelator.F A.El) (Core.listRelator.F D.El)) := calc
        (Relation.Comp (β := B.arr.El) (Core.listRelator.map R0) (Core.listRelator.map R1) : _root_.Rel (List A.El) (List D.El))
        _ = (Core.listRelator.map (Relation.Comp R0 R1) : _root_.Rel (List A.El) (List D.El)) := by rel_step [] (Fcomp.rel (C := A) (D := B) (E := D) R0 R1)
    -- the premise `R ∩ S ⊑ R` of the citation is the row `meetLe` at its own parameters, which the match assigns:
    -- here `R`, `S` are the caller's variables 1, 0, not `meetLe`'s 0, 1
    lean theorem nMeet' {A B : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel A.El B.El) : LE.le (α := _root_.Rel (List A.El) (List B.El)) (Core.listRelator.map (R1 ⊓ R0) : _root_.Rel (Core.listRelator.F A.El) (Core.listRelator.F B.El)) (Core.listRelator.map R1) := calc
        (Core.listRelator.map (R1 ⊓ R0) : _root_.Rel (List A.El) (List B.El))
        _ ≤ (Core.listRelator.map R1 : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (Lmono.rel (A := A) (B := B) (R1 ⊓ R0) R1 (by rel_step [] (defCallCite.meetLe.rel (A := A) (B := B) R1 R0)))
    -- a compound argument `N(S)` and a `𝟙`: the premises of `slides` are the rows `upN` and `idN`, stated at the
    -- citation's objects `Obj.inst ts [N(A), …] A'` where the rows read the caller's `N(A)` (`objNorm`)
    theorem slides(Ta : A ⟶ A', Tb : B ⟶ B', X : A' ⟶ B', Y : A' ⟶ B', X' : A ⟶ B, Y' : A ⟶ B) if Ta X ⊑ X' Tb, Ta Y ⊑ Y' Tb then Ta (X ∪ Y) ⊑ (X' ∪ Y') Tb by Rel.Lang.Tm.union_slides_den
    lean theorem upN' {A B : Obj} (R0 : _root_.Rel A.El B.El) : LE.le (α := _root_.Rel (List A.El) (List B.El)) (Relation.Comp (β := List B.El) (Core.listRelator.map R0) (@up.rel B) : List A.El → List B.El → Prop) (Relation.Comp (β := List A.El) (@up.rel A) (Core.listRelator.map R0) : List A.El → List B.El → Prop) := calc
        (Relation.Comp (β := B.arr.El) (Core.listRelator.map R0) (@up.rel B) : _root_.Rel (List A.El) (List B.El))
        _ ≤ (Relation.Comp (β := A.arr.El) (@up.rel A) (Core.listRelator.map R0) : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (upLax' (A := A) (B := B) R0)
    -- a decoy sibling of `upN`'s shape: the premise `N(S) up ⊑ up N(S)` of `slides` tries it first and must refuse it
    lean theorem downN' {A B : Obj} (R0 : _root_.Rel A.El B.El) : LE.le (α := _root_.Rel (List A.El) (List B.El)) (Relation.Comp (β := List B.El) (Core.listRelator.map R0) (@down.rel B) : List A.El → List B.El → Prop) (Relation.Comp (β := List A.El) (@down.rel A) (Core.listRelator.map R0) : List A.El → List B.El → Prop) := calc
        (Relation.Comp (β := B.arr.El) (Core.listRelator.map R0) (@down.rel B) : _root_.Rel (List A.El) (List B.El))
        _ ≤ (Relation.Comp (β := A.arr.El) (@down.rel A) (Core.listRelator.map R0) : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (downLax.rel (A := A) (B := B) R0)
    lean theorem idN' {A B : Obj} (R0 : _root_.Rel A.El B.El) : LE.le (α := _root_.Rel (List A.El) (List B.El)) (Core.listRelator.map R0 : _root_.Rel (Core.listRelator.F A.El) (Core.listRelator.F B.El)) (Core.listRelator.map R0) := le_of_eq (
      calc
        (Core.listRelator.map R0 : _root_.Rel (List A.El) (List B.El))
        _ = (Core.listRelator.map R0 : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (idComm.rel (A := A.arr) (B := B.arr) (Core.listRelator.map R0)))
    lean theorem upIdN' {A B : Obj} (R0 : _root_.Rel A.El B.El) : LE.le (α := _root_.Rel (List A.El) (List B.El)) (Relation.Comp (Core.listRelator.map R0) (@up.rel B ⊔ Eq) : List A.El → List B.El → Prop) (Relation.Comp (@up.rel A ⊔ Eq) (Core.listRelator.map R0) : List A.El → List B.El → Prop) := calc
        (Relation.Comp (Core.listRelator.map R0) (@up.rel B ⊔ Eq) : _root_.Rel (List A.El) (List B.El))
        _ ≤ (Relation.Comp (@up.rel A ⊔ Eq) (Core.listRelator.map R0) : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (slides.rel (A := A.arr) (A' := B.arr) (B := A.arr) (B' := B.arr) (Core.listRelator.map R0) (Core.listRelator.map R0) (@up.rel B) (Eq) (@up.rel A) (Eq) (by rel_step [] (upN' (A := A) (B := B) R0)) (by rel_step [] (idN' (A := A) (B := B) R0)))
    -- the argument `inl` names a second summand no side does (the law rewrites a part, `N(T)` outside): the
    -- citation chooses it, a metavariable the match assigns, not the placeholder of an object variable
    lean theorem nInl' {A B D E : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel (B.El ⊕ D.El) E.El) : Eq (α := _root_.Rel (List A.El) (List E.El)) (Relation.Comp (β := List B.El) (Core.listRelator.map R0) (Relation.Comp (β := List (B.El ⊕ D.El)) (Core.listRelator.map Core.Rel.inl) (Core.listRelator.map R1)) : List A.El → List E.El → Prop) (Relation.Comp (β := List (B.El ⊕ D.El)) (Core.listRelator.map (Relation.Comp R0 Core.Rel.inl)) (Core.listRelator.map R1) : List A.El → List E.El → Prop) := calc
        (Relation.Comp (β := B.arr.El) (Core.listRelator.map R0) (Relation.Comp (β := (B.sum D).arr.El) (Core.listRelator.map Core.Rel.inl) (Core.listRelator.map R1)) : _root_.Rel (List A.El) (List E.El))
        _ = (Relation.Comp (β := (B.sum D).arr.El) (Core.listRelator.map (Relation.Comp R0 Core.Rel.inl)) (Core.listRelator.map R1) : _root_.Rel (List A.El) (List E.El)) := by rel_step [] (nFuse.rel (A := A) (B := B) (D := B.sum D) R0 (Core.Rel.inl))
    -- a law's `X°` at `X := R S ∪ T` reads the whole relation conversed, a row's `S° R° ∪ T°` the converse pushed
    -- to the leaves: one relation once `denSimp` pushes `°` through `;` and `∪`
    lean theorem nConvComp' {A B D : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel B.El D.El) (R2 : _root_.Rel A.El D.El) : Eq (α := _root_.Rel (List D.El) (List A.El)) (Core.listRelator.map (Relation.Comp (flip R1) (flip R0) ⊔ flip R2) : _root_.Rel (Core.listRelator.F D.El) (Core.listRelator.F A.El)) (flip (Core.listRelator.map (Relation.Comp R0 R1 ⊔ R2))) := calc
        (Core.listRelator.map (Relation.Comp (flip R1) (flip R0) ⊔ flip R2) : _root_.Rel (List D.El) (List A.El))
        _ = (flip (Core.listRelator.map (Relation.Comp R0 R1 ⊔ R2)) : _root_.Rel (List D.El) (List A.El)) := by rel_step [] (Lconv.rel (A := A) (B := D) (Relation.Comp R0 R1 ⊔ R2))

-- a row whose `nil` source nothing fixes (`listFix.nilF`) is stated at every source, so a step whose `nil` follows
-- `π₁`, at the source `A`, cites it in that context
open Rel.Programs.prelude Rel.Programs.listFix in
rel_program nilOpenSrc where
    lean theorem nilAfter' {A B «nilAfter#0» «nilAfter#1» : Obj} (R0 : _root_.Rel A.El B.El) : Eq (α := _root_.Rel («nilAfter#0».El × «nilAfter#1».El) (List B.El)) (Relation.Comp (Core.Rel.graph Prod.fst) (Relation.Comp (β := List A.El) (@nilDen «nilAfter#0» A) (Core.listRelator.map R0)) : «nilAfter#0».El × «nilAfter#1».El → List B.El → Prop) (Relation.Comp (Core.Rel.graph Prod.fst) (@nilDen «nilAfter#0» B) : «nilAfter#0».El × «nilAfter#1».El → List B.El → Prop) := calc
        (Relation.Comp (Core.Rel.graph Prod.fst) (Relation.Comp (β := A.arr.El) (@nilDen «nilAfter#0» A) (Core.listRelator.map R0)) : _root_.Rel («nilAfter#0».El × «nilAfter#1».El) (List B.El))
        _ = (Relation.Comp (Core.Rel.graph Prod.fst) (@nilDen «nilAfter#0» B) : _root_.Rel («nilAfter#0».El × «nilAfter#1».El) (List B.El)) := by rel_step [] (nilF' (A := A) (B := B) («nilF#0» := «nilAfter#0») R0)

-- `Sq` reads `S` twice, so its use stays a call, and `⊑` does not pass through it
/-- error: line 223, col 5: sqUnder: step at line 226, col 7: Rel.Lang.TestFixObj.defCallTwice.proof.meetLe proves Tm.den ((ρ.bind 0 (Tm.den ρ (Tm.var 0))).bind 1 (Tm.den ρ (Tm.var 1))) ((Tm.var 0).meet (Tm.var 1)) ≤
  Tm.den ((ρ.bind 0 (Tm.den ρ (Tm.var 0))).bind 1 (Tm.den ρ (Tm.var 1))) (Tm.var 0), not Tm.den ρ ((Tm.call [2] `Sq none [] ((Tm.var 2).comp (Tm.var 2))).arg ((Tm.var 0).meet (Tm.var 1))) ≤
  Tm.den ρ ((Tm.var 0).comp (Tm.var 0)); no part of the step is the cited law (1/2 factors, 0 contexts:[]) -/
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

-- A declared relator with composition and monotonicity still needs converse and identity.

/-- error: line 235, col 5: `W` is the relator of `obj W` only with its laws (AOP §5.1) proved, and no theorem row states `W(R°) = W(R)°`; `W(𝟙) = 𝟙`, or on the canonical values of a definition `c` the three rows `c ⊑ W(𝟙)`, `ran(c) W(𝟙) ran(c) = ran(c)` and `𝟙 ⊑ c c°`: add each as `theorem <name>(…) : … by <lemma>` -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program objRelatorLaws where
    obj W(A) = P(A)
    W(S : B ⟶ C) : W(B) ⟶ W(C) ≜ (∋ S)/∋ ∩ ((∋ S°)/∋)°
    theorem pComp(R : B ⟶ C, S : C ⟶ D) : W(R S) = W(R) W(S) by Rel.Lang.Tm.pComp_den
    theorem pMono(R : B ⟶ C, S : B ⟶ C) if R ⊑ S then W(R) ⊑ W(S) by Rel.Lang.Tm.pMono_den

/-- error: line 244, col 5: `W` at line 244 is the relator of `obj W` at line 243: its type is [B] ⟶ C, and the relator of its parameters' types is W(B) ⟶ W(C) -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program objRelatorType where
    obj W(A) = P(A)
    W(S : B ⟶ C) : [B] ⟶ C ≜ ∋ S


-- CYL-SET: 600 rows, a `List.cons` spine 600 deep in the program's literal, past what the code generator compiles in
-- one constant (`maxRecDepth`); `Embed.addCut` compiles it in shallow pieces, and `programOf` reads all rows back.
rel_program manyRows where
    obj ℕ = 0…3
    d1 : ℕ ⟶ ℕ ≜ 𝟙
    d2 : ℕ ⟶ ℕ ≜ 𝟙
    d3 : ℕ ⟶ ℕ ≜ 𝟙
    d4 : ℕ ⟶ ℕ ≜ 𝟙
    d5 : ℕ ⟶ ℕ ≜ 𝟙
    d6 : ℕ ⟶ ℕ ≜ 𝟙
    d7 : ℕ ⟶ ℕ ≜ 𝟙
    d8 : ℕ ⟶ ℕ ≜ 𝟙
    d9 : ℕ ⟶ ℕ ≜ 𝟙
    d10 : ℕ ⟶ ℕ ≜ 𝟙
    d11 : ℕ ⟶ ℕ ≜ 𝟙
    d12 : ℕ ⟶ ℕ ≜ 𝟙
    d13 : ℕ ⟶ ℕ ≜ 𝟙
    d14 : ℕ ⟶ ℕ ≜ 𝟙
    d15 : ℕ ⟶ ℕ ≜ 𝟙
    d16 : ℕ ⟶ ℕ ≜ 𝟙
    d17 : ℕ ⟶ ℕ ≜ 𝟙
    d18 : ℕ ⟶ ℕ ≜ 𝟙
    d19 : ℕ ⟶ ℕ ≜ 𝟙
    d20 : ℕ ⟶ ℕ ≜ 𝟙
    d21 : ℕ ⟶ ℕ ≜ 𝟙
    d22 : ℕ ⟶ ℕ ≜ 𝟙
    d23 : ℕ ⟶ ℕ ≜ 𝟙
    d24 : ℕ ⟶ ℕ ≜ 𝟙
    d25 : ℕ ⟶ ℕ ≜ 𝟙
    d26 : ℕ ⟶ ℕ ≜ 𝟙
    d27 : ℕ ⟶ ℕ ≜ 𝟙
    d28 : ℕ ⟶ ℕ ≜ 𝟙
    d29 : ℕ ⟶ ℕ ≜ 𝟙
    d30 : ℕ ⟶ ℕ ≜ 𝟙
    d31 : ℕ ⟶ ℕ ≜ 𝟙
    d32 : ℕ ⟶ ℕ ≜ 𝟙
    d33 : ℕ ⟶ ℕ ≜ 𝟙
    d34 : ℕ ⟶ ℕ ≜ 𝟙
    d35 : ℕ ⟶ ℕ ≜ 𝟙
    d36 : ℕ ⟶ ℕ ≜ 𝟙
    d37 : ℕ ⟶ ℕ ≜ 𝟙
    d38 : ℕ ⟶ ℕ ≜ 𝟙
    d39 : ℕ ⟶ ℕ ≜ 𝟙
    d40 : ℕ ⟶ ℕ ≜ 𝟙
    d41 : ℕ ⟶ ℕ ≜ 𝟙
    d42 : ℕ ⟶ ℕ ≜ 𝟙
    d43 : ℕ ⟶ ℕ ≜ 𝟙
    d44 : ℕ ⟶ ℕ ≜ 𝟙
    d45 : ℕ ⟶ ℕ ≜ 𝟙
    d46 : ℕ ⟶ ℕ ≜ 𝟙
    d47 : ℕ ⟶ ℕ ≜ 𝟙
    d48 : ℕ ⟶ ℕ ≜ 𝟙
    d49 : ℕ ⟶ ℕ ≜ 𝟙
    d50 : ℕ ⟶ ℕ ≜ 𝟙
    d51 : ℕ ⟶ ℕ ≜ 𝟙
    d52 : ℕ ⟶ ℕ ≜ 𝟙
    d53 : ℕ ⟶ ℕ ≜ 𝟙
    d54 : ℕ ⟶ ℕ ≜ 𝟙
    d55 : ℕ ⟶ ℕ ≜ 𝟙
    d56 : ℕ ⟶ ℕ ≜ 𝟙
    d57 : ℕ ⟶ ℕ ≜ 𝟙
    d58 : ℕ ⟶ ℕ ≜ 𝟙
    d59 : ℕ ⟶ ℕ ≜ 𝟙
    d60 : ℕ ⟶ ℕ ≜ 𝟙
    d61 : ℕ ⟶ ℕ ≜ 𝟙
    d62 : ℕ ⟶ ℕ ≜ 𝟙
    d63 : ℕ ⟶ ℕ ≜ 𝟙
    d64 : ℕ ⟶ ℕ ≜ 𝟙
    d65 : ℕ ⟶ ℕ ≜ 𝟙
    d66 : ℕ ⟶ ℕ ≜ 𝟙
    d67 : ℕ ⟶ ℕ ≜ 𝟙
    d68 : ℕ ⟶ ℕ ≜ 𝟙
    d69 : ℕ ⟶ ℕ ≜ 𝟙
    d70 : ℕ ⟶ ℕ ≜ 𝟙
    d71 : ℕ ⟶ ℕ ≜ 𝟙
    d72 : ℕ ⟶ ℕ ≜ 𝟙
    d73 : ℕ ⟶ ℕ ≜ 𝟙
    d74 : ℕ ⟶ ℕ ≜ 𝟙
    d75 : ℕ ⟶ ℕ ≜ 𝟙
    d76 : ℕ ⟶ ℕ ≜ 𝟙
    d77 : ℕ ⟶ ℕ ≜ 𝟙
    d78 : ℕ ⟶ ℕ ≜ 𝟙
    d79 : ℕ ⟶ ℕ ≜ 𝟙
    d80 : ℕ ⟶ ℕ ≜ 𝟙
    d81 : ℕ ⟶ ℕ ≜ 𝟙
    d82 : ℕ ⟶ ℕ ≜ 𝟙
    d83 : ℕ ⟶ ℕ ≜ 𝟙
    d84 : ℕ ⟶ ℕ ≜ 𝟙
    d85 : ℕ ⟶ ℕ ≜ 𝟙
    d86 : ℕ ⟶ ℕ ≜ 𝟙
    d87 : ℕ ⟶ ℕ ≜ 𝟙
    d88 : ℕ ⟶ ℕ ≜ 𝟙
    d89 : ℕ ⟶ ℕ ≜ 𝟙
    d90 : ℕ ⟶ ℕ ≜ 𝟙
    d91 : ℕ ⟶ ℕ ≜ 𝟙
    d92 : ℕ ⟶ ℕ ≜ 𝟙
    d93 : ℕ ⟶ ℕ ≜ 𝟙
    d94 : ℕ ⟶ ℕ ≜ 𝟙
    d95 : ℕ ⟶ ℕ ≜ 𝟙
    d96 : ℕ ⟶ ℕ ≜ 𝟙
    d97 : ℕ ⟶ ℕ ≜ 𝟙
    d98 : ℕ ⟶ ℕ ≜ 𝟙
    d99 : ℕ ⟶ ℕ ≜ 𝟙
    d100 : ℕ ⟶ ℕ ≜ 𝟙
    d101 : ℕ ⟶ ℕ ≜ 𝟙
    d102 : ℕ ⟶ ℕ ≜ 𝟙
    d103 : ℕ ⟶ ℕ ≜ 𝟙
    d104 : ℕ ⟶ ℕ ≜ 𝟙
    d105 : ℕ ⟶ ℕ ≜ 𝟙
    d106 : ℕ ⟶ ℕ ≜ 𝟙
    d107 : ℕ ⟶ ℕ ≜ 𝟙
    d108 : ℕ ⟶ ℕ ≜ 𝟙
    d109 : ℕ ⟶ ℕ ≜ 𝟙
    d110 : ℕ ⟶ ℕ ≜ 𝟙
    d111 : ℕ ⟶ ℕ ≜ 𝟙
    d112 : ℕ ⟶ ℕ ≜ 𝟙
    d113 : ℕ ⟶ ℕ ≜ 𝟙
    d114 : ℕ ⟶ ℕ ≜ 𝟙
    d115 : ℕ ⟶ ℕ ≜ 𝟙
    d116 : ℕ ⟶ ℕ ≜ 𝟙
    d117 : ℕ ⟶ ℕ ≜ 𝟙
    d118 : ℕ ⟶ ℕ ≜ 𝟙
    d119 : ℕ ⟶ ℕ ≜ 𝟙
    d120 : ℕ ⟶ ℕ ≜ 𝟙
    d121 : ℕ ⟶ ℕ ≜ 𝟙
    d122 : ℕ ⟶ ℕ ≜ 𝟙
    d123 : ℕ ⟶ ℕ ≜ 𝟙
    d124 : ℕ ⟶ ℕ ≜ 𝟙
    d125 : ℕ ⟶ ℕ ≜ 𝟙
    d126 : ℕ ⟶ ℕ ≜ 𝟙
    d127 : ℕ ⟶ ℕ ≜ 𝟙
    d128 : ℕ ⟶ ℕ ≜ 𝟙
    d129 : ℕ ⟶ ℕ ≜ 𝟙
    d130 : ℕ ⟶ ℕ ≜ 𝟙
    d131 : ℕ ⟶ ℕ ≜ 𝟙
    d132 : ℕ ⟶ ℕ ≜ 𝟙
    d133 : ℕ ⟶ ℕ ≜ 𝟙
    d134 : ℕ ⟶ ℕ ≜ 𝟙
    d135 : ℕ ⟶ ℕ ≜ 𝟙
    d136 : ℕ ⟶ ℕ ≜ 𝟙
    d137 : ℕ ⟶ ℕ ≜ 𝟙
    d138 : ℕ ⟶ ℕ ≜ 𝟙
    d139 : ℕ ⟶ ℕ ≜ 𝟙
    d140 : ℕ ⟶ ℕ ≜ 𝟙
    d141 : ℕ ⟶ ℕ ≜ 𝟙
    d142 : ℕ ⟶ ℕ ≜ 𝟙
    d143 : ℕ ⟶ ℕ ≜ 𝟙
    d144 : ℕ ⟶ ℕ ≜ 𝟙
    d145 : ℕ ⟶ ℕ ≜ 𝟙
    d146 : ℕ ⟶ ℕ ≜ 𝟙
    d147 : ℕ ⟶ ℕ ≜ 𝟙
    d148 : ℕ ⟶ ℕ ≜ 𝟙
    d149 : ℕ ⟶ ℕ ≜ 𝟙
    d150 : ℕ ⟶ ℕ ≜ 𝟙
    d151 : ℕ ⟶ ℕ ≜ 𝟙
    d152 : ℕ ⟶ ℕ ≜ 𝟙
    d153 : ℕ ⟶ ℕ ≜ 𝟙
    d154 : ℕ ⟶ ℕ ≜ 𝟙
    d155 : ℕ ⟶ ℕ ≜ 𝟙
    d156 : ℕ ⟶ ℕ ≜ 𝟙
    d157 : ℕ ⟶ ℕ ≜ 𝟙
    d158 : ℕ ⟶ ℕ ≜ 𝟙
    d159 : ℕ ⟶ ℕ ≜ 𝟙
    d160 : ℕ ⟶ ℕ ≜ 𝟙
    d161 : ℕ ⟶ ℕ ≜ 𝟙
    d162 : ℕ ⟶ ℕ ≜ 𝟙
    d163 : ℕ ⟶ ℕ ≜ 𝟙
    d164 : ℕ ⟶ ℕ ≜ 𝟙
    d165 : ℕ ⟶ ℕ ≜ 𝟙
    d166 : ℕ ⟶ ℕ ≜ 𝟙
    d167 : ℕ ⟶ ℕ ≜ 𝟙
    d168 : ℕ ⟶ ℕ ≜ 𝟙
    d169 : ℕ ⟶ ℕ ≜ 𝟙
    d170 : ℕ ⟶ ℕ ≜ 𝟙
    d171 : ℕ ⟶ ℕ ≜ 𝟙
    d172 : ℕ ⟶ ℕ ≜ 𝟙
    d173 : ℕ ⟶ ℕ ≜ 𝟙
    d174 : ℕ ⟶ ℕ ≜ 𝟙
    d175 : ℕ ⟶ ℕ ≜ 𝟙
    d176 : ℕ ⟶ ℕ ≜ 𝟙
    d177 : ℕ ⟶ ℕ ≜ 𝟙
    d178 : ℕ ⟶ ℕ ≜ 𝟙
    d179 : ℕ ⟶ ℕ ≜ 𝟙
    d180 : ℕ ⟶ ℕ ≜ 𝟙
    d181 : ℕ ⟶ ℕ ≜ 𝟙
    d182 : ℕ ⟶ ℕ ≜ 𝟙
    d183 : ℕ ⟶ ℕ ≜ 𝟙
    d184 : ℕ ⟶ ℕ ≜ 𝟙
    d185 : ℕ ⟶ ℕ ≜ 𝟙
    d186 : ℕ ⟶ ℕ ≜ 𝟙
    d187 : ℕ ⟶ ℕ ≜ 𝟙
    d188 : ℕ ⟶ ℕ ≜ 𝟙
    d189 : ℕ ⟶ ℕ ≜ 𝟙
    d190 : ℕ ⟶ ℕ ≜ 𝟙
    d191 : ℕ ⟶ ℕ ≜ 𝟙
    d192 : ℕ ⟶ ℕ ≜ 𝟙
    d193 : ℕ ⟶ ℕ ≜ 𝟙
    d194 : ℕ ⟶ ℕ ≜ 𝟙
    d195 : ℕ ⟶ ℕ ≜ 𝟙
    d196 : ℕ ⟶ ℕ ≜ 𝟙
    d197 : ℕ ⟶ ℕ ≜ 𝟙
    d198 : ℕ ⟶ ℕ ≜ 𝟙
    d199 : ℕ ⟶ ℕ ≜ 𝟙
    d200 : ℕ ⟶ ℕ ≜ 𝟙
    d201 : ℕ ⟶ ℕ ≜ 𝟙
    d202 : ℕ ⟶ ℕ ≜ 𝟙
    d203 : ℕ ⟶ ℕ ≜ 𝟙
    d204 : ℕ ⟶ ℕ ≜ 𝟙
    d205 : ℕ ⟶ ℕ ≜ 𝟙
    d206 : ℕ ⟶ ℕ ≜ 𝟙
    d207 : ℕ ⟶ ℕ ≜ 𝟙
    d208 : ℕ ⟶ ℕ ≜ 𝟙
    d209 : ℕ ⟶ ℕ ≜ 𝟙
    d210 : ℕ ⟶ ℕ ≜ 𝟙
    d211 : ℕ ⟶ ℕ ≜ 𝟙
    d212 : ℕ ⟶ ℕ ≜ 𝟙
    d213 : ℕ ⟶ ℕ ≜ 𝟙
    d214 : ℕ ⟶ ℕ ≜ 𝟙
    d215 : ℕ ⟶ ℕ ≜ 𝟙
    d216 : ℕ ⟶ ℕ ≜ 𝟙
    d217 : ℕ ⟶ ℕ ≜ 𝟙
    d218 : ℕ ⟶ ℕ ≜ 𝟙
    d219 : ℕ ⟶ ℕ ≜ 𝟙
    d220 : ℕ ⟶ ℕ ≜ 𝟙
    d221 : ℕ ⟶ ℕ ≜ 𝟙
    d222 : ℕ ⟶ ℕ ≜ 𝟙
    d223 : ℕ ⟶ ℕ ≜ 𝟙
    d224 : ℕ ⟶ ℕ ≜ 𝟙
    d225 : ℕ ⟶ ℕ ≜ 𝟙
    d226 : ℕ ⟶ ℕ ≜ 𝟙
    d227 : ℕ ⟶ ℕ ≜ 𝟙
    d228 : ℕ ⟶ ℕ ≜ 𝟙
    d229 : ℕ ⟶ ℕ ≜ 𝟙
    d230 : ℕ ⟶ ℕ ≜ 𝟙
    d231 : ℕ ⟶ ℕ ≜ 𝟙
    d232 : ℕ ⟶ ℕ ≜ 𝟙
    d233 : ℕ ⟶ ℕ ≜ 𝟙
    d234 : ℕ ⟶ ℕ ≜ 𝟙
    d235 : ℕ ⟶ ℕ ≜ 𝟙
    d236 : ℕ ⟶ ℕ ≜ 𝟙
    d237 : ℕ ⟶ ℕ ≜ 𝟙
    d238 : ℕ ⟶ ℕ ≜ 𝟙
    d239 : ℕ ⟶ ℕ ≜ 𝟙
    d240 : ℕ ⟶ ℕ ≜ 𝟙
    d241 : ℕ ⟶ ℕ ≜ 𝟙
    d242 : ℕ ⟶ ℕ ≜ 𝟙
    d243 : ℕ ⟶ ℕ ≜ 𝟙
    d244 : ℕ ⟶ ℕ ≜ 𝟙
    d245 : ℕ ⟶ ℕ ≜ 𝟙
    d246 : ℕ ⟶ ℕ ≜ 𝟙
    d247 : ℕ ⟶ ℕ ≜ 𝟙
    d248 : ℕ ⟶ ℕ ≜ 𝟙
    d249 : ℕ ⟶ ℕ ≜ 𝟙
    d250 : ℕ ⟶ ℕ ≜ 𝟙
    d251 : ℕ ⟶ ℕ ≜ 𝟙
    d252 : ℕ ⟶ ℕ ≜ 𝟙
    d253 : ℕ ⟶ ℕ ≜ 𝟙
    d254 : ℕ ⟶ ℕ ≜ 𝟙
    d255 : ℕ ⟶ ℕ ≜ 𝟙
    d256 : ℕ ⟶ ℕ ≜ 𝟙
    d257 : ℕ ⟶ ℕ ≜ 𝟙
    d258 : ℕ ⟶ ℕ ≜ 𝟙
    d259 : ℕ ⟶ ℕ ≜ 𝟙
    d260 : ℕ ⟶ ℕ ≜ 𝟙
    d261 : ℕ ⟶ ℕ ≜ 𝟙
    d262 : ℕ ⟶ ℕ ≜ 𝟙
    d263 : ℕ ⟶ ℕ ≜ 𝟙
    d264 : ℕ ⟶ ℕ ≜ 𝟙
    d265 : ℕ ⟶ ℕ ≜ 𝟙
    d266 : ℕ ⟶ ℕ ≜ 𝟙
    d267 : ℕ ⟶ ℕ ≜ 𝟙
    d268 : ℕ ⟶ ℕ ≜ 𝟙
    d269 : ℕ ⟶ ℕ ≜ 𝟙
    d270 : ℕ ⟶ ℕ ≜ 𝟙
    d271 : ℕ ⟶ ℕ ≜ 𝟙
    d272 : ℕ ⟶ ℕ ≜ 𝟙
    d273 : ℕ ⟶ ℕ ≜ 𝟙
    d274 : ℕ ⟶ ℕ ≜ 𝟙
    d275 : ℕ ⟶ ℕ ≜ 𝟙
    d276 : ℕ ⟶ ℕ ≜ 𝟙
    d277 : ℕ ⟶ ℕ ≜ 𝟙
    d278 : ℕ ⟶ ℕ ≜ 𝟙
    d279 : ℕ ⟶ ℕ ≜ 𝟙
    d280 : ℕ ⟶ ℕ ≜ 𝟙
    d281 : ℕ ⟶ ℕ ≜ 𝟙
    d282 : ℕ ⟶ ℕ ≜ 𝟙
    d283 : ℕ ⟶ ℕ ≜ 𝟙
    d284 : ℕ ⟶ ℕ ≜ 𝟙
    d285 : ℕ ⟶ ℕ ≜ 𝟙
    d286 : ℕ ⟶ ℕ ≜ 𝟙
    d287 : ℕ ⟶ ℕ ≜ 𝟙
    d288 : ℕ ⟶ ℕ ≜ 𝟙
    d289 : ℕ ⟶ ℕ ≜ 𝟙
    d290 : ℕ ⟶ ℕ ≜ 𝟙
    d291 : ℕ ⟶ ℕ ≜ 𝟙
    d292 : ℕ ⟶ ℕ ≜ 𝟙
    d293 : ℕ ⟶ ℕ ≜ 𝟙
    d294 : ℕ ⟶ ℕ ≜ 𝟙
    d295 : ℕ ⟶ ℕ ≜ 𝟙
    d296 : ℕ ⟶ ℕ ≜ 𝟙
    d297 : ℕ ⟶ ℕ ≜ 𝟙
    d298 : ℕ ⟶ ℕ ≜ 𝟙
    d299 : ℕ ⟶ ℕ ≜ 𝟙
    d300 : ℕ ⟶ ℕ ≜ 𝟙
    d301 : ℕ ⟶ ℕ ≜ 𝟙
    d302 : ℕ ⟶ ℕ ≜ 𝟙
    d303 : ℕ ⟶ ℕ ≜ 𝟙
    d304 : ℕ ⟶ ℕ ≜ 𝟙
    d305 : ℕ ⟶ ℕ ≜ 𝟙
    d306 : ℕ ⟶ ℕ ≜ 𝟙
    d307 : ℕ ⟶ ℕ ≜ 𝟙
    d308 : ℕ ⟶ ℕ ≜ 𝟙
    d309 : ℕ ⟶ ℕ ≜ 𝟙
    d310 : ℕ ⟶ ℕ ≜ 𝟙
    d311 : ℕ ⟶ ℕ ≜ 𝟙
    d312 : ℕ ⟶ ℕ ≜ 𝟙
    d313 : ℕ ⟶ ℕ ≜ 𝟙
    d314 : ℕ ⟶ ℕ ≜ 𝟙
    d315 : ℕ ⟶ ℕ ≜ 𝟙
    d316 : ℕ ⟶ ℕ ≜ 𝟙
    d317 : ℕ ⟶ ℕ ≜ 𝟙
    d318 : ℕ ⟶ ℕ ≜ 𝟙
    d319 : ℕ ⟶ ℕ ≜ 𝟙
    d320 : ℕ ⟶ ℕ ≜ 𝟙
    d321 : ℕ ⟶ ℕ ≜ 𝟙
    d322 : ℕ ⟶ ℕ ≜ 𝟙
    d323 : ℕ ⟶ ℕ ≜ 𝟙
    d324 : ℕ ⟶ ℕ ≜ 𝟙
    d325 : ℕ ⟶ ℕ ≜ 𝟙
    d326 : ℕ ⟶ ℕ ≜ 𝟙
    d327 : ℕ ⟶ ℕ ≜ 𝟙
    d328 : ℕ ⟶ ℕ ≜ 𝟙
    d329 : ℕ ⟶ ℕ ≜ 𝟙
    d330 : ℕ ⟶ ℕ ≜ 𝟙
    d331 : ℕ ⟶ ℕ ≜ 𝟙
    d332 : ℕ ⟶ ℕ ≜ 𝟙
    d333 : ℕ ⟶ ℕ ≜ 𝟙
    d334 : ℕ ⟶ ℕ ≜ 𝟙
    d335 : ℕ ⟶ ℕ ≜ 𝟙
    d336 : ℕ ⟶ ℕ ≜ 𝟙
    d337 : ℕ ⟶ ℕ ≜ 𝟙
    d338 : ℕ ⟶ ℕ ≜ 𝟙
    d339 : ℕ ⟶ ℕ ≜ 𝟙
    d340 : ℕ ⟶ ℕ ≜ 𝟙
    d341 : ℕ ⟶ ℕ ≜ 𝟙
    d342 : ℕ ⟶ ℕ ≜ 𝟙
    d343 : ℕ ⟶ ℕ ≜ 𝟙
    d344 : ℕ ⟶ ℕ ≜ 𝟙
    d345 : ℕ ⟶ ℕ ≜ 𝟙
    d346 : ℕ ⟶ ℕ ≜ 𝟙
    d347 : ℕ ⟶ ℕ ≜ 𝟙
    d348 : ℕ ⟶ ℕ ≜ 𝟙
    d349 : ℕ ⟶ ℕ ≜ 𝟙
    d350 : ℕ ⟶ ℕ ≜ 𝟙
    d351 : ℕ ⟶ ℕ ≜ 𝟙
    d352 : ℕ ⟶ ℕ ≜ 𝟙
    d353 : ℕ ⟶ ℕ ≜ 𝟙
    d354 : ℕ ⟶ ℕ ≜ 𝟙
    d355 : ℕ ⟶ ℕ ≜ 𝟙
    d356 : ℕ ⟶ ℕ ≜ 𝟙
    d357 : ℕ ⟶ ℕ ≜ 𝟙
    d358 : ℕ ⟶ ℕ ≜ 𝟙
    d359 : ℕ ⟶ ℕ ≜ 𝟙
    d360 : ℕ ⟶ ℕ ≜ 𝟙
    d361 : ℕ ⟶ ℕ ≜ 𝟙
    d362 : ℕ ⟶ ℕ ≜ 𝟙
    d363 : ℕ ⟶ ℕ ≜ 𝟙
    d364 : ℕ ⟶ ℕ ≜ 𝟙
    d365 : ℕ ⟶ ℕ ≜ 𝟙
    d366 : ℕ ⟶ ℕ ≜ 𝟙
    d367 : ℕ ⟶ ℕ ≜ 𝟙
    d368 : ℕ ⟶ ℕ ≜ 𝟙
    d369 : ℕ ⟶ ℕ ≜ 𝟙
    d370 : ℕ ⟶ ℕ ≜ 𝟙
    d371 : ℕ ⟶ ℕ ≜ 𝟙
    d372 : ℕ ⟶ ℕ ≜ 𝟙
    d373 : ℕ ⟶ ℕ ≜ 𝟙
    d374 : ℕ ⟶ ℕ ≜ 𝟙
    d375 : ℕ ⟶ ℕ ≜ 𝟙
    d376 : ℕ ⟶ ℕ ≜ 𝟙
    d377 : ℕ ⟶ ℕ ≜ 𝟙
    d378 : ℕ ⟶ ℕ ≜ 𝟙
    d379 : ℕ ⟶ ℕ ≜ 𝟙
    d380 : ℕ ⟶ ℕ ≜ 𝟙
    d381 : ℕ ⟶ ℕ ≜ 𝟙
    d382 : ℕ ⟶ ℕ ≜ 𝟙
    d383 : ℕ ⟶ ℕ ≜ 𝟙
    d384 : ℕ ⟶ ℕ ≜ 𝟙
    d385 : ℕ ⟶ ℕ ≜ 𝟙
    d386 : ℕ ⟶ ℕ ≜ 𝟙
    d387 : ℕ ⟶ ℕ ≜ 𝟙
    d388 : ℕ ⟶ ℕ ≜ 𝟙
    d389 : ℕ ⟶ ℕ ≜ 𝟙
    d390 : ℕ ⟶ ℕ ≜ 𝟙
    d391 : ℕ ⟶ ℕ ≜ 𝟙
    d392 : ℕ ⟶ ℕ ≜ 𝟙
    d393 : ℕ ⟶ ℕ ≜ 𝟙
    d394 : ℕ ⟶ ℕ ≜ 𝟙
    d395 : ℕ ⟶ ℕ ≜ 𝟙
    d396 : ℕ ⟶ ℕ ≜ 𝟙
    d397 : ℕ ⟶ ℕ ≜ 𝟙
    d398 : ℕ ⟶ ℕ ≜ 𝟙
    d399 : ℕ ⟶ ℕ ≜ 𝟙
    d400 : ℕ ⟶ ℕ ≜ 𝟙
    d401 : ℕ ⟶ ℕ ≜ 𝟙
    d402 : ℕ ⟶ ℕ ≜ 𝟙
    d403 : ℕ ⟶ ℕ ≜ 𝟙
    d404 : ℕ ⟶ ℕ ≜ 𝟙
    d405 : ℕ ⟶ ℕ ≜ 𝟙
    d406 : ℕ ⟶ ℕ ≜ 𝟙
    d407 : ℕ ⟶ ℕ ≜ 𝟙
    d408 : ℕ ⟶ ℕ ≜ 𝟙
    d409 : ℕ ⟶ ℕ ≜ 𝟙
    d410 : ℕ ⟶ ℕ ≜ 𝟙
    d411 : ℕ ⟶ ℕ ≜ 𝟙
    d412 : ℕ ⟶ ℕ ≜ 𝟙
    d413 : ℕ ⟶ ℕ ≜ 𝟙
    d414 : ℕ ⟶ ℕ ≜ 𝟙
    d415 : ℕ ⟶ ℕ ≜ 𝟙
    d416 : ℕ ⟶ ℕ ≜ 𝟙
    d417 : ℕ ⟶ ℕ ≜ 𝟙
    d418 : ℕ ⟶ ℕ ≜ 𝟙
    d419 : ℕ ⟶ ℕ ≜ 𝟙
    d420 : ℕ ⟶ ℕ ≜ 𝟙
    d421 : ℕ ⟶ ℕ ≜ 𝟙
    d422 : ℕ ⟶ ℕ ≜ 𝟙
    d423 : ℕ ⟶ ℕ ≜ 𝟙
    d424 : ℕ ⟶ ℕ ≜ 𝟙
    d425 : ℕ ⟶ ℕ ≜ 𝟙
    d426 : ℕ ⟶ ℕ ≜ 𝟙
    d427 : ℕ ⟶ ℕ ≜ 𝟙
    d428 : ℕ ⟶ ℕ ≜ 𝟙
    d429 : ℕ ⟶ ℕ ≜ 𝟙
    d430 : ℕ ⟶ ℕ ≜ 𝟙
    d431 : ℕ ⟶ ℕ ≜ 𝟙
    d432 : ℕ ⟶ ℕ ≜ 𝟙
    d433 : ℕ ⟶ ℕ ≜ 𝟙
    d434 : ℕ ⟶ ℕ ≜ 𝟙
    d435 : ℕ ⟶ ℕ ≜ 𝟙
    d436 : ℕ ⟶ ℕ ≜ 𝟙
    d437 : ℕ ⟶ ℕ ≜ 𝟙
    d438 : ℕ ⟶ ℕ ≜ 𝟙
    d439 : ℕ ⟶ ℕ ≜ 𝟙
    d440 : ℕ ⟶ ℕ ≜ 𝟙
    d441 : ℕ ⟶ ℕ ≜ 𝟙
    d442 : ℕ ⟶ ℕ ≜ 𝟙
    d443 : ℕ ⟶ ℕ ≜ 𝟙
    d444 : ℕ ⟶ ℕ ≜ 𝟙
    d445 : ℕ ⟶ ℕ ≜ 𝟙
    d446 : ℕ ⟶ ℕ ≜ 𝟙
    d447 : ℕ ⟶ ℕ ≜ 𝟙
    d448 : ℕ ⟶ ℕ ≜ 𝟙
    d449 : ℕ ⟶ ℕ ≜ 𝟙
    d450 : ℕ ⟶ ℕ ≜ 𝟙
    d451 : ℕ ⟶ ℕ ≜ 𝟙
    d452 : ℕ ⟶ ℕ ≜ 𝟙
    d453 : ℕ ⟶ ℕ ≜ 𝟙
    d454 : ℕ ⟶ ℕ ≜ 𝟙
    d455 : ℕ ⟶ ℕ ≜ 𝟙
    d456 : ℕ ⟶ ℕ ≜ 𝟙
    d457 : ℕ ⟶ ℕ ≜ 𝟙
    d458 : ℕ ⟶ ℕ ≜ 𝟙
    d459 : ℕ ⟶ ℕ ≜ 𝟙
    d460 : ℕ ⟶ ℕ ≜ 𝟙
    d461 : ℕ ⟶ ℕ ≜ 𝟙
    d462 : ℕ ⟶ ℕ ≜ 𝟙
    d463 : ℕ ⟶ ℕ ≜ 𝟙
    d464 : ℕ ⟶ ℕ ≜ 𝟙
    d465 : ℕ ⟶ ℕ ≜ 𝟙
    d466 : ℕ ⟶ ℕ ≜ 𝟙
    d467 : ℕ ⟶ ℕ ≜ 𝟙
    d468 : ℕ ⟶ ℕ ≜ 𝟙
    d469 : ℕ ⟶ ℕ ≜ 𝟙
    d470 : ℕ ⟶ ℕ ≜ 𝟙
    d471 : ℕ ⟶ ℕ ≜ 𝟙
    d472 : ℕ ⟶ ℕ ≜ 𝟙
    d473 : ℕ ⟶ ℕ ≜ 𝟙
    d474 : ℕ ⟶ ℕ ≜ 𝟙
    d475 : ℕ ⟶ ℕ ≜ 𝟙
    d476 : ℕ ⟶ ℕ ≜ 𝟙
    d477 : ℕ ⟶ ℕ ≜ 𝟙
    d478 : ℕ ⟶ ℕ ≜ 𝟙
    d479 : ℕ ⟶ ℕ ≜ 𝟙
    d480 : ℕ ⟶ ℕ ≜ 𝟙
    d481 : ℕ ⟶ ℕ ≜ 𝟙
    d482 : ℕ ⟶ ℕ ≜ 𝟙
    d483 : ℕ ⟶ ℕ ≜ 𝟙
    d484 : ℕ ⟶ ℕ ≜ 𝟙
    d485 : ℕ ⟶ ℕ ≜ 𝟙
    d486 : ℕ ⟶ ℕ ≜ 𝟙
    d487 : ℕ ⟶ ℕ ≜ 𝟙
    d488 : ℕ ⟶ ℕ ≜ 𝟙
    d489 : ℕ ⟶ ℕ ≜ 𝟙
    d490 : ℕ ⟶ ℕ ≜ 𝟙
    d491 : ℕ ⟶ ℕ ≜ 𝟙
    d492 : ℕ ⟶ ℕ ≜ 𝟙
    d493 : ℕ ⟶ ℕ ≜ 𝟙
    d494 : ℕ ⟶ ℕ ≜ 𝟙
    d495 : ℕ ⟶ ℕ ≜ 𝟙
    d496 : ℕ ⟶ ℕ ≜ 𝟙
    d497 : ℕ ⟶ ℕ ≜ 𝟙
    d498 : ℕ ⟶ ℕ ≜ 𝟙
    d499 : ℕ ⟶ ℕ ≜ 𝟙
    d500 : ℕ ⟶ ℕ ≜ 𝟙
    d501 : ℕ ⟶ ℕ ≜ 𝟙
    d502 : ℕ ⟶ ℕ ≜ 𝟙
    d503 : ℕ ⟶ ℕ ≜ 𝟙
    d504 : ℕ ⟶ ℕ ≜ 𝟙
    d505 : ℕ ⟶ ℕ ≜ 𝟙
    d506 : ℕ ⟶ ℕ ≜ 𝟙
    d507 : ℕ ⟶ ℕ ≜ 𝟙
    d508 : ℕ ⟶ ℕ ≜ 𝟙
    d509 : ℕ ⟶ ℕ ≜ 𝟙
    d510 : ℕ ⟶ ℕ ≜ 𝟙
    d511 : ℕ ⟶ ℕ ≜ 𝟙
    d512 : ℕ ⟶ ℕ ≜ 𝟙
    d513 : ℕ ⟶ ℕ ≜ 𝟙
    d514 : ℕ ⟶ ℕ ≜ 𝟙
    d515 : ℕ ⟶ ℕ ≜ 𝟙
    d516 : ℕ ⟶ ℕ ≜ 𝟙
    d517 : ℕ ⟶ ℕ ≜ 𝟙
    d518 : ℕ ⟶ ℕ ≜ 𝟙
    d519 : ℕ ⟶ ℕ ≜ 𝟙
    d520 : ℕ ⟶ ℕ ≜ 𝟙
    d521 : ℕ ⟶ ℕ ≜ 𝟙
    d522 : ℕ ⟶ ℕ ≜ 𝟙
    d523 : ℕ ⟶ ℕ ≜ 𝟙
    d524 : ℕ ⟶ ℕ ≜ 𝟙
    d525 : ℕ ⟶ ℕ ≜ 𝟙
    d526 : ℕ ⟶ ℕ ≜ 𝟙
    d527 : ℕ ⟶ ℕ ≜ 𝟙
    d528 : ℕ ⟶ ℕ ≜ 𝟙
    d529 : ℕ ⟶ ℕ ≜ 𝟙
    d530 : ℕ ⟶ ℕ ≜ 𝟙
    d531 : ℕ ⟶ ℕ ≜ 𝟙
    d532 : ℕ ⟶ ℕ ≜ 𝟙
    d533 : ℕ ⟶ ℕ ≜ 𝟙
    d534 : ℕ ⟶ ℕ ≜ 𝟙
    d535 : ℕ ⟶ ℕ ≜ 𝟙
    d536 : ℕ ⟶ ℕ ≜ 𝟙
    d537 : ℕ ⟶ ℕ ≜ 𝟙
    d538 : ℕ ⟶ ℕ ≜ 𝟙
    d539 : ℕ ⟶ ℕ ≜ 𝟙
    d540 : ℕ ⟶ ℕ ≜ 𝟙
    d541 : ℕ ⟶ ℕ ≜ 𝟙
    d542 : ℕ ⟶ ℕ ≜ 𝟙
    d543 : ℕ ⟶ ℕ ≜ 𝟙
    d544 : ℕ ⟶ ℕ ≜ 𝟙
    d545 : ℕ ⟶ ℕ ≜ 𝟙
    d546 : ℕ ⟶ ℕ ≜ 𝟙
    d547 : ℕ ⟶ ℕ ≜ 𝟙
    d548 : ℕ ⟶ ℕ ≜ 𝟙
    d549 : ℕ ⟶ ℕ ≜ 𝟙
    d550 : ℕ ⟶ ℕ ≜ 𝟙
    d551 : ℕ ⟶ ℕ ≜ 𝟙
    d552 : ℕ ⟶ ℕ ≜ 𝟙
    d553 : ℕ ⟶ ℕ ≜ 𝟙
    d554 : ℕ ⟶ ℕ ≜ 𝟙
    d555 : ℕ ⟶ ℕ ≜ 𝟙
    d556 : ℕ ⟶ ℕ ≜ 𝟙
    d557 : ℕ ⟶ ℕ ≜ 𝟙
    d558 : ℕ ⟶ ℕ ≜ 𝟙
    d559 : ℕ ⟶ ℕ ≜ 𝟙
    d560 : ℕ ⟶ ℕ ≜ 𝟙
    d561 : ℕ ⟶ ℕ ≜ 𝟙
    d562 : ℕ ⟶ ℕ ≜ 𝟙
    d563 : ℕ ⟶ ℕ ≜ 𝟙
    d564 : ℕ ⟶ ℕ ≜ 𝟙
    d565 : ℕ ⟶ ℕ ≜ 𝟙
    d566 : ℕ ⟶ ℕ ≜ 𝟙
    d567 : ℕ ⟶ ℕ ≜ 𝟙
    d568 : ℕ ⟶ ℕ ≜ 𝟙
    d569 : ℕ ⟶ ℕ ≜ 𝟙
    d570 : ℕ ⟶ ℕ ≜ 𝟙
    d571 : ℕ ⟶ ℕ ≜ 𝟙
    d572 : ℕ ⟶ ℕ ≜ 𝟙
    d573 : ℕ ⟶ ℕ ≜ 𝟙
    d574 : ℕ ⟶ ℕ ≜ 𝟙
    d575 : ℕ ⟶ ℕ ≜ 𝟙
    d576 : ℕ ⟶ ℕ ≜ 𝟙
    d577 : ℕ ⟶ ℕ ≜ 𝟙
    d578 : ℕ ⟶ ℕ ≜ 𝟙
    d579 : ℕ ⟶ ℕ ≜ 𝟙
    d580 : ℕ ⟶ ℕ ≜ 𝟙
    d581 : ℕ ⟶ ℕ ≜ 𝟙
    d582 : ℕ ⟶ ℕ ≜ 𝟙
    d583 : ℕ ⟶ ℕ ≜ 𝟙
    d584 : ℕ ⟶ ℕ ≜ 𝟙
    d585 : ℕ ⟶ ℕ ≜ 𝟙
    d586 : ℕ ⟶ ℕ ≜ 𝟙
    d587 : ℕ ⟶ ℕ ≜ 𝟙
    d588 : ℕ ⟶ ℕ ≜ 𝟙
    d589 : ℕ ⟶ ℕ ≜ 𝟙
    d590 : ℕ ⟶ ℕ ≜ 𝟙
    d591 : ℕ ⟶ ℕ ≜ 𝟙
    d592 : ℕ ⟶ ℕ ≜ 𝟙
    d593 : ℕ ⟶ ℕ ≜ 𝟙
    d594 : ℕ ⟶ ℕ ≜ 𝟙
    d595 : ℕ ⟶ ℕ ≜ 𝟙
    d596 : ℕ ⟶ ℕ ≜ 𝟙
    d597 : ℕ ⟶ ℕ ≜ 𝟙
    d598 : ℕ ⟶ ℕ ≜ 𝟙
    d599 : ℕ ⟶ ℕ ≜ 𝟙
    d600 : ℕ ⟶ ℕ ≜ 𝟙

run_meta do
  let p ← Rel.Lang.Expand.programOf (m := Lean.Meta.MetaM) `Rel.Lang.TestFixObj.manyRows
  unless p.length == 601 do throwError "manyRows: {p.length} rows read back, 601 written"

-- a step cites the theorem's hypothesis `h` as a law with no parameters: on the whole step, inside a context by
-- congruence (`=`, the second hypothesis), inside the monotone context `L( )` (`⊑`)
open Rel.Programs.prelude Rel.Programs.listFix in
rel_program hypCite where
    lean theorem hypWhole' {A B : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel A.El B.El) (h1 : R0 = R1) : R1 = R0 := calc
        (R1 : _root_.Rel A.El B.El)
        _ = (R0 : _root_.Rel A.El B.El) := by rel_step [] h1
    lean theorem hypEq' {A B D : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel A.El B.El) (R2 : _root_.Rel B.El D.El) (h1 : R2 ≤ R2) (h2 : R0 = R1) : Relation.Comp R0 R2 = Relation.Comp R1 R2 := calc
        (Relation.Comp R0 R2 : _root_.Rel A.El D.El)
        _ = (Relation.Comp R1 R2 : _root_.Rel A.El D.El) := by rel_step [] h2
    lean theorem hypLe' {A B : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel A.El B.El) (h1 : R0 ≤ R1) : LE.le (α := _root_.Rel (List A.El) (List B.El)) (Core.listRelator.map R0 : _root_.Rel (Core.listRelator.F A.El) (Core.listRelator.F B.El)) (Core.listRelator.map R1) := calc
        (Core.listRelator.map R0 : _root_.Rel (List A.El) (List B.El))
        _ ≤ (Core.listRelator.map R1 : _root_.Rel (List A.El) (List B.El)) := by rel_step [] h1

/-- error: line 875, col 5: hypOff: step at line 878, col 7: the hypothesis h proves Tm.den ρ (Tm.var 0) = Tm.den ρ (Tm.var 1), not Tm.den ρ ((Tm.var 2).comp (Tm.var 0)) = Tm.den ρ ((Tm.var 0).comp (Tm.var 2)); no part of the step is the cited law (2/2 factors, 0 contexts:[]) -/
#guard_msgs in
open Rel.Programs.prelude in
rel_program hypAbsent where
    obj K = {a}
    theorem hypOff(R : K ⟶ K, S : K ⟶ K, T : K ⟶ K) if h : R = S then T R = R T := calc
      T R
        = := h
      R T

end Rel.Lang.TestFixObj
