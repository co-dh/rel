# CALC-FIRST lessons

- (cfeal) `eAl` no longer exists at fe106f0: SET-TYPE replaced it by `pAl : P(F(R,L(R))) P(al) ⊑ P(al) P(L(R))`.
  Its calc needs no `lamLax`: `pComp`, `pMono` (premise from the sibling `alNat` via `siblingValuation`), `pComp`.
- A citation argument `al` has source `F(A,L⁺(A))` (`?+(?×μ)`), which does not unify with `F(R,L(R))`'s target
  `B+(B×[B])`, though the step text `F(R,L(R)) al` types. Cite al's body `[τ, (𝟙×ne) cons]` instead.
- The guard: a call `P(X)` at an `F` argument reads its converse operand as `dom(F(𝟙,𝟙)) ; var k`, the law's body as
  `𝟙 ; var k`. After `Tm.den` unfolds, `dom` is `Prim.den d A A [⟨A,A,T⟩]`, stuck. Dropped by three general rules in
  `denRules`: `Core.Rel.rpair_fst_snd` (`⟨π₁,π₂⟩ = 𝟙`), `Core.Rel.inl_inr_union` (`[inl,inr] = 𝟙`),
  `Prim.den_domRow_id` (`dom(𝟙) = 𝟙`, row as a variable `d = domRow`, discharged by defeq like `prodUni_dom_comp_den`).
- `Prim.den_domRow_id` stated with `𝟙 A.El` in the pattern never matched: simp's key is `Obj.El *`, the reduced
  relator's `𝟙` sits at its carrier (`A.El ⊕ …`). Taking `T` with premise `hT : T = 𝟙 _` (closed by defeq) fires.
  Probe a simp set in a scratch module with `simp only [...]; trace_state` before rebuilding the programs.
- `Tm.pAl_den` and `Tm.alNat_pt'` deleted; `Tm.domLpId_den` stays (`cpLax_den` uses it).
- A rule with hypothesis `T.den ρ = 𝟙` never fires: the `denSimp` discharger closes an equation only by `isDefEq`.
- (cfcp) `cpLax` is a calc by `lamLax`; premises from siblings `cpTotal : dom(cp) = 𝟙` (`Tm.cpTotal_den`, a totality
  fact like `movesTotal`), `cpPre`, `cpPreC`. `Tm.cpLax_den`, `Tm.domLpId_den` deleted.
- A row's `F(R,S)°` elaborates by `convTm` as `F(R°,S°)` with `⟨π₁R°,π₂S°⟩`; a law's `G°` at `G := F(R,S)` is
  `(rpair (fst≫R) (snd≫S))°`, stuck. `denSimp` now pushes it: `Core.Rel.rpair_proj_recip` (Relator.lean).
  So state a converse-premise sibling at the pushed form (`F(R°,P(S)°) …`), never as `F(R,P(S))° …`: `holes` is
  syntactic, and `F(R,P(S))°` against `F(R°,P(S°))` differs in several parts, so `pConv` finds no context.
- A program theorem with no parameters cannot name an object in `∋(P(B))` ("expected an object"): cite a definition
  (`dom(cp)`) instead. A `_den` cited by `by` must take its objects before `ρ` (`{A B} (ρ : Val)`), or the
  statement `∀ ρ, …` does not unify.
- Editing `Rel/Core/*` rebuilds everything (~7 min in a worktree); a stale seed rebuilt 8 modules (~12 min) first.
