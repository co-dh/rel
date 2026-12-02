import Rel.Programs.Prelude

/-! # The blocks world -/

namespace Rel.Programs

open Rel.Programs.prelude in
rel_program blocks where
    obj X = {A,B,C}                               -- the blocks
    obj N = 0…12                                  -- counts: a bound fixed before the search, the 13 states
    obj St = P(X×X)                                 -- a state: the set of its pairs
    S₀ : X ⟶ X ≜ {(C,A),(A,A),(B,B)}              -- C on A, A and B on the table
    G : X ⟶ X ≜ {(A,B),(B,C)}                     -- A on B, B on C

    R(S : X ⟶ X) : X ⟶ X ≜ S ∩ ∼𝟙                 -- b rests on another block
    M(S : X ⟶ X) : X ⟶ X ≜ ∼(R(S)°⊤ ∪ (⊤R(S)))    -- the moves allowed
    S'(S : X ⟶ X, p : X ⟶ X) : X ⟶ X ≜ (S ∩ ∼(p⊤)) ∪ p   -- the state after the move p
    h(S : X ⟶ X) ≜ G ⊑ S                          -- S holds the goal

    c : P(X×X) ⟶ P(X×X)×(X×X) ≜ ⟨𝟙,M(∋)⟩            -- a state, each move it allows
    ⇝ : P(X×X)×(X×X) ⟶ X×X ≜ S'(π₁∋,π₂)            -- the pairs it leads to
    t : P(X×X) ⟶ P(X×X) ≜ cΛ(⇝)                     -- one move
    s₀ : P(X×X) ⟶ P(X×X) ≜ ran(Λ(⊤(X,X)⟨𝟙,S₀⟩))     -- the start state
    r : P(X×X) ⟶ [N] ≜ dom(s₀)Λ(⊤) elems                -- the array 0…12, one fold round each
    steps(D : A ⟶ D, B : D ⟶ D) : D×N ⟶ D×N ≜ ran(r⦇⟨D,D⊤{(0,0)}⟩, π₁ ∪ (π₁⟨π₁B,π₂ succ⟩)⦈)   -- (s,k): s is k steps of B from D
    Q : P(X×X) ⟶ P(X×X) ≜ ran(steps(s₀,t)π₁)            -- the reachable states
    H : P(X×X) ⟶ P(X×X) ≜ Qh(∋)                     -- the reachable states holding G
    C : P(X×X)×N ⟶ P(X×X)×N ≜ steps(H,(Qt)°)            -- each state with each walk length to H
    W : P(X×X) ⟶ N ≜ (Cπ₁)°(Cπ₂)
    δ : P(X×X) ⟶ N ≜ Λ(W) elems est(≤)                   -- the distance to the goal
    K : P(X×X) ⟶ P(X×X)×(X×X) ≜ Qc dom(Λ(⇝)δ succ ∩ (π₁δ))   -- the moves that take the distance down by one
    ≼ : A×B ⟶ A×B ≜ π₁ < π₁° ∪ (π₁π₁° ∩ (π₂ ≤ π₂°))   -- moves in lexicographic order
    σ : P(X×X) ⟶ X×X ≜ Λ(Kπ₂) elems est(≼)               -- the move chosen in each state
    nx : P(X×X) ⟶ P(X×X) ≜ ⟨dom(σ),σ⟩Λ(⇝)           -- the state it leads to
    Z : P(X×X)×N ⟶ P(X×X)×N ≜ steps(s₀,nx)            -- the chosen path, with each state's step
    ζ : N ⟶ P(X×X) ≜ (Zπ₂)°(Zπ₁)                   -- the k-th state
    plan : N ⟶ X×X ≜ ζσ                           -- the k-th move

    test plan = {(0,(C,C)),(1,(B,C)),(2,(A,B))}  -- C to the table, B onto C, A onto B



end Rel.Programs
