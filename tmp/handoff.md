# FIXF-6 handoff 3 (agent ab6899)

Merged agent-ad0c branch (clean). Build log of the last run: /data/tmp/job/f6e.log (`lake build RelRun Rel Rel.Lang.Laws.Lambek`).
RelRun is green. Fixed so far: ObjOrder, RepCanon, RepCols, RepPack, RepStruct (induction A -> `match A` + recursion,
because `induction` rejects the nested Obj), TableIO, PlanSpecGather (same conversion in gatherCols_builds), Laws/Relator
(PF index `{b}` everywhere; sum/prod arms of toEl/toEl_surj written as `match x with` because a direct `.inl` pattern
on `(F.sum G _).El X` is stuck).

Still failing (exact first lines):
- Rel/Lang/Laws/Lambek.lean: 18:22, 30:22, 41:22, 57:22, 72:22 "Invalid dotted identifier notation: The expected type of `.inl`
  (f.sum ?m ⋯).El ?m" -> same fix as Relator: write `x` arms as `match x with | .inl a => ..`, or use `Sum.inl`
  in results; split_len/split_join/join_split `.X` arms `rfl` fail the same way. Line 131: `Function.Bijective` unknown
  (use `Function.Injective F.alpha ∧ Function.Surjective F.alpha` or `import Mathlib`-free spelling; Bijective is Mathlib?
  In core Lean it is `Function.Bijective`? the error says unknown: state it as the conjunction).
  Unknown identifier `ts` at 49,52 (PF.split_join `.one`/`.const` arms: use `rename`, the arm binds `_` for ts).
- Rel/RepCast.lean:109 Missing cases (Obj.fix _) in a Vals cast match.
- Rel/Lang/PlanSpecNone.lean:147 missing `fix` case; 162, 324, 354, 392, 433 `induction` unsupported on nested Obj
  (convert to `match A with` + recursion as in RepStruct/PlanSpecGather); 274, 288 missing `fix` cases.
- Rel/Lang/Laws/FoldUP.lean:17,20 "type expected, got (PF Obj : Bool → Type)" -> master FIXF-4 code uses unindexed `PF Obj`;
  give `{b : Bool} (F : PF Obj b)`; same likely in other Laws files that use `PF Obj` (query use_site for Rel.Lang.PF).
- Later modules not yet reached.
Not committed to Tm.alpha / Elab (later steps).
