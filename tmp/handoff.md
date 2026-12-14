# CL-M2 B3 handoff

## Done
- A5_1, A8_1, A7_5_Van, A5_7_ListBeads are rel_modules of calc chains; old rel_program, XLean, GEN_PROGS, AllPrograms
  import and Laws/Aop{A5_1,A8_1,A7_5_Van,A5_7_ListBeads} deleted.
- Laws added in Rel/Lang/Laws/Prog.lean: hooks listRelator, BiRelator.prod, galois_ldiv; mapInter, prodCompSnd,
  prodCompFst, catLax (stated on `⦇𝟙, cons⦈ʳₚ`, since the prelude defining `cat` sits above Prog).
- Not ported in A8_1: recip_comp_Λ_le_recip_eps (needs a Λ-cancellation law), singletonMap_comp_eps (one citation).

## Step 1 (done, 13a0b0f)
- Rebased on df48904 (B1+B2); Prog.lean resolved: hooks in the header block, prodCompFst/Snd with products, catLax
  after foldRP_up. Lesson: `checkout --ours` on a partly conflicted file drops the other side's clean hunks.

## In progress: A7_1 (WIP commit)
- New laws in Prog.lean: ldivMap (after divMap), lamIdEntire (after lamIdMonic), simpleCompInf (after domInter),
  recipRdiv and ldivId (Division section, before Row.est_cor).
- A7_1.lean rewritten as a rel_module: lamCompLb singletonMapCompLb memLeftDivEq lamCompEst singletonMapCompEst
  bigUnionCompLb; skipped lamCompEstContext, powerRelMapCompEst. Still to do: AllPrograms import (line ~106).

## Left (not started)
| File        | Rows                                                                                                                         |
|-------------|------------------------------------------------------------------------------------------------------------------------------|
| A7_1        | singletonMapCompLb lamCompLb memLeftDivEq lamCompEst lamCompEstContext singletonMapCompEst powerRelMapCompEst bigUnionCompLb |
| A7_2        | greedy fmapEstCompLeFmapEpsComp distributesOfPres                                                                            |
| A7_3_Party  | monotonic rows, partyMono partyAbsorb graphLeLamEst                                                                          |
| A7_7_Filter | filterAlgComm filterAlg filterMono                                                                                           |
| A7_7_MSS    | mssMono mssStepPlus mssStep consCompSum prefAlgCompSum                                                                       |

- `Row.est_cor` is Rel.Prog.Row.est_cor in Rel/Lang/Laws/Prog.lean (for A7_1, A7_2, A7_3_Party).
- Laws modules: AopA7_1 (imported by AopA7_3_Party, AopA7_7_TakeWhile), AopA7_2 (AopA10_1, AopA7_3_Party, EstPoly),
  AopA7_3_Party (PartyCost), AopA7_7_Filter (AopA5_6_ListCombinators, AopA7_7_TakeWhile) stay; AopA7_7_MSS goes with
  its port.

## Anchors and errors
- Step pattern: monotone step as a direct term (`Core.Rel.comp_mono le_rfl h`, `GaloisConnection.monotone_u ...`),
  reassociation `by rel_step [] rfl`, unfolding `by rel_step [def] rfl`; rel_step elaborates its argument without
  the expected type, so implicit Obj args need `(α := A.El)`.
- A rel_module importing Prelude.SourceLean is refused; `@[rel] def` is refused.
