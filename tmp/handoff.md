# LC316D3 handoff (checkpoint)
Done: generic laws lamEstSwap, lamFun, lamFunEst, compRanComp (Rel/Lang/Laws/NextGreater.lean, after lamEst_iff);
foldLCongr (Rel/Lang/Laws/GreedyFold.lean, end); port of Cand/Least/least_mem/least_pop (predicate R) in
Rel/Lang/Laws/RemoveDup.lean (beam: 0 errors).
Left: instance laws in RemoveDup.lean (candSwap, candFold, laterSimple/Entire, guard*, before order, greedyMono,
lam arrays, stackInv, stackStep), program Rel/Programs/RemoveDupLetters.lean with the calc spec = rdl, AllPrograms, gates.
