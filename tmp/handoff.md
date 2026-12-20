# LC316D2 handoff (worktree /home/dh/repo/rel/.claude/worktrees/agent-a5c4dccef4ecd6f53, branch worktree-agent-a5c4dccef4ecd6f53)

## Done (commit after 9a2ddee on base 9bd5654)
- Rel/Lang/Laws/NextGreater.lean: lamEst_iff_of (hand-ported from 4617e44), lamEst_iff its flat case.
- Rel/Lang/Laws/GreedyFold.lean: foldDen_extr (greedyFoldL_den's induction at any R; greedyFoldL_den now calls it);
  Rel.Prog.greedyFoldL, citable by rel_step:
  G ≫ Λ ⦇e, S⦈ ≫ est Q = G ≫ ⦇Λ e ≫ est Q, Λ S ≫ est Q⦈, premises: G ≤ 𝟙, closed under init (hGi), Q strict total
  order on U (ht: Q b c ∨ Q c b ∨ b = c, htr, has), hU, hmono from the extreme only ((Λ ⦇e,S⦈ ≫ est Q) xs u), and
  lamDen arrays for e at (), S everywhere, ⦇e,S⦈ on G.
- Gates: build GreedyFold MssGreedy MssScan MonoStack green; make noreduce listban pointfree axioms relcore rc=0.

## Brute force (/data/tmp/sd-port/LC316Brute.lean, 5461 lists) — all premises of the plan hold
- stepset: ⋃_{z∈G(p,{x}∪R)} G(z++[x], R) = G(p++[x], R)   (cand as a fold, Gstep z (x,R) = G(z++[x], R))
- extreme: least_Lt G(p++[x],R) ∈ G(u++[x],R), u = least of G(p,{x}∪R)   (hmono of greedyFoldL; plain mono fails 398)
- refine: least_Lt G(st++[x], R) = stackStep st x R for the reachable stack st   (refineFails = 0)
- localInv: the reachable st is the least of G(st, {x}∪R)   (J can be a coreflexive on the step input alone)

## Left
1. Program module Rel/Programs/RemoveDupLetters.lean (rel_module): A, cand, spec as on branch
   worktree-agent-a53f61be0e73c7b16 (5bea717); new rows: before (prefix-last order, point-free, no complement):
   cat° ≫ (𝟙 × (cons° ≫ π₁ ≫ (· < ·) ≫ ⟨𝟙, ⊤⟩ ≫ cons)) ≫ cat  ⊔  cat° ≫ (𝟙 × dom (cons°)) ≫ π₁;
   later (letter, set of later letters) as on that branch; Gstep : A.L × (A × A.P) ⟶ A.L =
   ⟨π₁, π₂ ≫ π₁⟩ ≫ snoc ≫ G-filter with R = π₂ ≫ π₂ ("every letter not in R kept": inclusion, no complement).
   Run make pointfree on a stub first; cand/spec/above needed pointfree-allow on that branch.
2. Order swap law (general, Laws): Λ X ≫ est Q = Λ X ≫ est Q' when X° ≫ X ⊓ Q = X° ≫ X ⊓ Q'; residue lex_key +
   cand_len (port from 4617e44 RemoveDup.lean; also Cand/Least/lt_ext/lt_diff/shape/least_mem/least_pop/least_step,
   pairwiseIff/setifyEq/candIff/specLeast — NOT go/least_go/stack_least).
3. cand = later ≫ ⦇nil, Gstep⦈ (pointwise residue, induction on snoc), Λ through the function later.
4. greedyFoldL at G = guard "each later set = next letter ∪ next later set" (closed under init); hmono from
   least_step + G(u'++[x],R) ⊆ G(p++[x],R) + stepF u ∈ G(u++[x],R).
5. Refinement: J ≫ Λ Gstep ≫ est before = J ≫ step (J: st least of G(st,{x}∪R)), plus a guarded foldL congruence
   (generalise foldrDen_congr_inv to foldDen). Then #guards cbacdcbc -> acdb, bcabc -> abc, abacb -> abc, AllPrograms.

## Anchors
- Prog greedy law: Rel/Lang/Laws/GreedyFold.lean, section "The greedy fold in program words" (end of file).
- In namespace Rel.Prog anonymous ⟨..⟩ (terms and fun patterns) parses as the relation pair: use Exists.intro /
  And.intro / obtain.
