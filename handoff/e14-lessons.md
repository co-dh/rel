# PLAN-THM-E14 lessons

- NodeSound unit 1 (PlanSound.lean): every `*_builds` lemma consumes the EXACT operand tables in the registers plus
  `op R S = .ok U` and kernel facts (CanOK, UnionPre, ConvPre, ...) about them. Under the relation nodeB's doc gives
  (plan table agrees with gen's on the pairs D admits, `Rel.Reps K (rep Y)`), those premises about the plan's own
  operands do not follow from gen's success. Arms join/diff/conv/rdiv/ldiv/nu/mu need either a plan-side success
  premise or a partial-correctness `Builds`; they stay hypotheses of `nodeSound_of`.
- Plan vs gen tables differ both ways: gen reads children through `Tm.code` (`memo` forces at `{}`: full table) while
  nodeB hands the child `D`; `GenK.diff` cuts `R` to `K` (`bound`) while nodeB's diff uses `boundOf r` uncut; gen's
  `mu` is `Tab.muLin` when `b.linIn k`, plan's `muB` is `Tab.mu`. So exact equality is false; only "equal on D".
- `tabB` is `funT [] (nodeB ..)`: use `funTab0C_builds` (PlanSound) — `funTab0_builds` wants a fixed shape `K V`,
  which a builder lemma that hands `ColsOf` cannot give (shape keeps column paths).
- `BldSound` fixes the table `X` before `kk` (∃ X, Reps ∧ ∀ kk, ...): `funT_builds` needs the answer values up front.
- `val`/`uni` need a `litSide` builds lemma; none exists.
- BldSound/VarsSound carry a base register array R0 (`Extends R0 rs`): a `nu`/`mu`/input binder answers fixed
  registers, so a builder spec over every `rs` has no instance.
- `hVar`/`hPrim` as premises are false at an unbound variable / a row with no recipe (plan throws, gen runs):
  NodeSound needs a non-refusal premise, or the arms a scope condition; `bldSound_var` covers the bound case.
- Arm premises speak of `R.gen`, the parent's gen reads `R.code` (memo forces at `{}`): `hJoin` does not follow from
  two gen-IHs even with success granted; needs `t.code` or a run-at-K-vs-{} agreement lemma.
- The BldSound continuation gives no `X.WF`, which pack and ldivTabMat_law ask for.
- funTab0C_builds copies funTab_builds' proof (ColsOf instead of fixed shape): fold one into the other later.

## unit 2

- BldSound picks `X` (with `X.WF`, `Reps K (t.den ρ)`) after `K` alone, BEFORE `D`, `rs`, `kk`: a binary arm builds
  child S at `rs ++ ys1` (after R's registers), and `boundOf r`/`domOf`/`lam` make child contexts `D` at build time.
  `X` after `D` (no DomHolds before it) made `.id` at `K = {}` demand a table of all of `𝟙` (false arms).
- Non-refusal `PlanOk σ s t` reads K's `Shape` (dom/ran/pairs known), never `D`; `DomHolds.shape` ties `D.shape` to
  `K.shape`. Unproved kinds fall to "every D of shape s builds from every state". diff's demand branch: (t,t,t).
- `Typed` premises are implications from the children's `Typed` (NodeSound gives them), never `∀ σ`.
- NodeSound carries `Grows`/`Typed` of `nodeB` (not of `tabB`): `tabB` is wf-recursive, so `rw [tabB]` before
  `Grows.funT` (no defeq unfolding). A composite body's `Typed` does NOT follow: `Typed.unionB` wants `AllGe m` of its
  operands, and a `var`'s `funT` may splice (`sideArg` answers input registers < m). Arms take it as a premise.
- Run success has no source once gen is gone: each arm names "op succeeds with its kernel facts on every WF tables".
  Those premises are false at the 2^63 / mu-cap bounds; the final theorem needs a run-success premise or a partial
  `Builds`.
- Closed children (`{}`): `bldSound_top` gives `rep X = T.den ρ` exactly (simp [Known.den, Core.Rel.id], Known.on).
- `(do (← a) ...) = .ok U` splitting: `cases h1 : a` + `rw [h1] at h`; after two rewrites the third bind is not
  syntactic, `replace h : (x >>= f) = _ := h` first.
- ldiv: nodeB calls `ldivSelB ldivB`, `ldivSelB_builds` is stated for `ldivOfB` only (no DivSpec-generic form).
- nu/mu: `nuB_builds`/`muB_builds` want one `fT : Tab → Except Tab` with `TabSpec` over every `rs`; BldSound's table
  is chosen after `R0`, and the loop variable binds registers (`fun _ _ _ => pure X`) living above any fixed `R0`.
- conv: `Tab.WF` is only `Vals.WF` of both sides, so the swapped context is WF; the open work is TabHolds of the
  swapped TabB (`regs` order n :: key ++ val vs n :: val ++ key) and the `.conv .inl/.inr` cases nodeB matches first.

## unit 4 (nu, mu)

Neither arm closes against the current NodeSound/VarsSound/BldSound; no code landed. Three missing facts:
- (a) VarsSound extension is false at foreign objects. nodeB binds the loop var to `fun _ _ _ => pure X'` at EVERY
  `A' B'`, `Val.bind` gives `𝟘` there, and VarsSound asks `BldSound .. (fun _ => pure X') (𝟘 : A' ⟶ B')` for all
  `A' B'`: `kk X'` is reached only through `hkk`, which needs `ColsOf A' X'.key` and `TabHolds X' Xt` with `rep Xt`
  representing `𝟘` - X's values. Fix: the loop builder checks its objects (throws off them), or VarsSound only at
  the objects a var is bound at (gen_sound's `Sound.bind`/`GenK.const` is typed).
- (b) Order of choice. `nuB_builds`/`muB_builds` take one `fT` with `TabSpec` at every layout `X'` and registers
  `rs`; the nu node's table `Tab.nu fT top` is fixed before `rs` (BldSound), but the body's table comes from
  `NodeSound b` at `σ' = (k, false, fun _ _ _ => pure X') :: σ` and a base containing the round registers, so it
  depends on `(X', rs)` and nothing says it is one table. gen_sound has no such gap: its table is `(t.gen η).runE K`,
  a function of the variables' tables. Needed: NodeSound's table a function of (K, the variables' TABLES), chosen
  before σ's registers and R0, e.g. `∃ T : (Nat → (A B) → Tab A B) → Known A B → Tab A B` up front, or BldSound's
  `X` read off a deterministic run. Proving renaming/frame invariance of `Builds` instead is not viable.
- (c) Monotonicity of `X ↦ b.den (ρ.bind k X)`: `Tab.nu` has no table law of its own; `GenK.nu_sound` (GenKFix:55)
  and `Tab.mu_holds` (RepWFOps:403) need `Monotonic Φ`, which gen_sound gets from `Tm.GenHyp`'s positivity; NodeSound
  has no such premise.
- Ready once (a)-(c) hold: thread a base `R0` through `TabSpec` (`Extends R0 rs →`), `TabSpec.after`,
  `fixRound_builds` (hS used at `rs0 ++ tabVals X`), `fixLoop_builds`, `fixB_builds` (rs0 = rs ++ tabVals X),
  `nuB_builds`, `muB_builds`; all uses are inside PlanSpecFix. Outer vars' registers survive into the round because
  `funT_builds` builds the body at `rs ++ pv`.
- mu also needs: `PlanOk`'s mu clause lacks `cap - 1 < USize.size` (`sizeB` throws past it); `muB_builds` wants the
  seed exactly `Z0` with `Tab.zero = .ok Z0`, so build the seed with `funTab0C_builds`+`zeroB_builds`, not
  `bldSound_top` (which gives only `rep = 𝟘`).

## unit 3 (conv, ldiv)

- Overlapping `nodeB`/`PlanOk` patterns: the generic `.conv R` equation is `nodeB.eq_15 σ D _ _ R hi hr` /
  `PlanOk.eq_7 σ s _ _ R hi hr`, `hi : ∀ C, B = A.sum C → R.conv ≍ (Tm.inl (A:=A) (B:=C)).conv → False` (inr alike).
  Dispatch by `by_cases` on them; the negation is `Classical.not_forall`/`not_imp` twice, `obtain ⟨rfl, ..⟩`, then
  `cases eq_of_heq e` (no `cases R` over 30 constructors).
- `exacts` is Mathlib: unknown tactic here. Use `first | exact .. | exact ..`.
- Inside `ldivSelB_builds`' proof the locals `hdR`, `hdG` already exist: a new hypothesis with those names is
  shadowed silently and fails far away with a type mismatch. Builder-fact hypotheses there are `dG dT dP dR`.
- `ldivSelB_builds` is now generic in `d`/`f`/`Td`/`Tot` (`DivSpec` + `Tot → LdivBitsPre ∧ Td` + Grows/Typed/Pushes 2/
  Runs of `d`); `ldivOfB` instance = `ldivBits_builds`' args, `ldivB` instance in `nodeSound_ldiv`.
- `ldivOfSpec hT h63` is a theorem: no `LdivOfSpec` premise is needed (rdiv still carries one, unused-able).
- inl°/inr°: `injConvB_*_builds` exist only for `Obj.band A B = none`; the band branch (`kscan .null` mask) has no
  builds lemma, so `NodeSound inl°/inr°` stay premises.

## unit 5
- `NodeSound t` = (∀ σ, VarsGrow σ → Grows ∧ Typed) ∧ ∃ T : Tabs → Known → Except _ (Tab), ∀ σ ρ θ R0, VarsGrow σ →
  VarsSound σ ρ θ R0 → BldSound R0 (PlanOk σ · t) (tabB σ · t) (t.den ρ) (T θ). The table is fixed before σ and
  registers, so a loop body's table is a function of X alone (`Tabs.bind`), which `TabSpec`/`Tab.nu` need.
- `loopVar A B X` throws at foreign objects (Val.bind reads 𝟘 there); VarsSound's `ok` is `BldOk` (builder runs),
  refuted at foreign objects by `Shape.dom`. PlanOk var = ∃ d b, lookup ∧ BldOk (b A B) s.
- ColsOf leaves an atom path free, so two ColsOf columns need not share `Cols.shape`: TabSpec's continuation is ColsOf.
- pack needs WF, so TabSpec carries `X.WF` (fixRound/fixLoop invariants carry WF of X').
- `intro` on a goal `BldSound ...` reached by `intro` through `VarsSound` had already introduced `{K}` (K✝): use
  `rename_i K` / `@h ...` (and `BldSound.mono m (@h ..)`, not `(h ..).mono`: the implicit K is instantiated eagerly).
- PlanOk is not defeq-unfolded: `by rw [PlanOk]; exact h`. `sizeB`'s `unless` is a `have __do_jp`: `dsimp only; split`.
- nu/mu semantics via `GenK.nu_sound`/`mu_sound` with S := .tab (.ok XS), φ X := .tab (Tb (θ.bind k X) {}), then
  `simp only [GenK.nu, Rel.runE.eq_1]` (+ `cond_false` for mu) to reach `.tab (.ok Y)`.
- Left as premises: body `Typed m (AllGe m)` (`hTyF`: funT splices a body answering outer registers, no lemma), node
  `Typed`, `Tab.nu`/`Tab.mu` succeed (+ CanOK, `T.n+2` unwrapped), InterPre on WF tables, WhereAgree.

## unit 7 (diff)
- NodeSound's `T` now takes `Dem` first: `∃ T : Dem → Tabs → Known → _, ... (T σ.dem θ)`. nodeB's diff picks S's
  context by `S.dem σ.dem [] true`, and the two branches give different exact tables, so no `T` fixed before σ works.
  Loops: `Vars.dem_loop : ((k,false,b) :: σ).dem = σ.dem.bind k false` (independent of X); bodySound's table is
  `Tb (σ.dem.bind k false) (θ.bind k X) {}`.
- diff's table: `do X ← TR δ θ K; X.diff (← TS δ θ (← if S.dem δ [] true then Prod.snd <$> GenK.bound {} X else
  pure K))`. `GenK.bound {}` is boundOf's context exactly (`bound_empty`: cut at `{}` is the identity).
- `boundOf_builds` (PlanSpecGather, after `nubB_builds`): stated over raw registers, the continuation gets the two
  `(k, cs)` sides; `DomHolds` is packed in PlanSound. nub kernel facts are total: `zMax_ok n` + `kseen_g`.
  `diffB`'s SelectSpec facts are total: `selPre_total`. Only premise left: `Tab.diff` and both nubs of R's table succeed.
- `(do let X ← TR K; ...) = .ok U` after `rw [eR]`: `show` the beta-reduced bind, `rw [eKS]`, `show` again, `rw [eS]`.
- Binder count of a `∀ es vs p k g f, h1 → h2 → h3 → _` lambda: 6 + 3 hypotheses (miscounting gives a type error
  on the last one, not an arity error).

## unit 6 (Typed)
- `hTyF` (loop body answers `AllGe m`) is false: the body's `tabB` can answer an outer variable's table (σ j = pure
  T0, T0.regs = [0], m = 1). `nuB_builds`/`muB_builds` now take `hTS`: the ROUND `bldF T >>= interB/unionB T` is
  `Typed m (AllGe m)`; the body alone only needs `Typed m True`.
- New in PlanSound: `Typed.tabB` (node Typed True ⇒ tabB Typed True, `funTOf` with S = range m),
  `Typed.selectBAny` / `Typed.unionBAny` (operands anywhere, also below m: body never spliced, `Typed.funTNS` +
  `Pushes.ns`), `Pushes.catB` (1). PlanSpecFix: `Typed.unionBody`. LdivSel: `Pushes.selBody` is now `Pushes 2`.
- Inside `theorem Typed.foo`, a bare `catB`/`canonT`/`tabB` in the statement or `rw` resolves to `Typed.catB` etc.:
  write `Plan.catB`, `rw [Plan.tabB]`.
- A multi-line `by` inside `| alt => exact f fun … => by` fails to parse; use `refine f fun … => ?_` then tactics.
- Blocked: `canonT`/`nubB`/`boundOf` on a table below m (conv, nu's `canonT top`, diff's `boundOf r`): `nubBoundB`'s
  `fail` reads `n`, typed only by the preceding `decLt` call, and `Typed.bind` cannot see across instructions.

## unit 9 (hMuT, hLdivT)
- `Typed.fixBody` now takes any `Xs` and a step-form `hTS` (`∀ Ts, AllGe (flatMap regs) → Typed … (step Ts)`) and
  answers `AllGe m U.regs` (what `funT`/`funTOf` need); `Typed.nuStep`/`Typed.muStep` turn a one-table round's typing
  into it. `fixB_builds` takes the step form; nu/muB_builds pass `fun m => Typed.nuStep (hTS m)`.
- A node premise that needs its children's typing is proved inside its `nodeSound_*` (which holds `NodeSound` of the
  children), not left as a `nodeSound_of` premise: `hMuT`/`hLdivT` are gone that way.
- `Pushes.ldivSelBody` (2: `lit` + `call1` of `ka + 2`): the tail is `Pushes.typed` of the `Typed 0` chain.

## unit 8 (conv, diff; nu, rdiv left)
- The cross-instruction index is `TypedE m d c` (PlanSpecCat), not a new `Typed`: `TypedE.bindT` now continues a closed
  prefix with ANY block (an open read of `d` is typed by the prefix). New in PlanSound: `guard_run` (rfl),
  `TypedE.guard` (open, `fail` reads `d`), `TypedE.call1Of` (closes `d ∈ args`), `Typed.nubBoundBAny`,
  `Pushes.ascSeenB` (1: listB's first ctor), `Pushes.nubBody` (2), `Typed.nubBAny`, `Typed.canonTAny`,
  `Typed.boundOfAny`; `Typed.tabB` moved up before `bldSound_diff`.
- conv's typing is proved inside `nodeSound_conv` (hConvT gone), diff's in `nodeSound_of`'s diff case (hDiffT gone:
  `selectBAny` sits after `nodeSound_diff`).
- `.le (by omega)` after `Pushes.bind` whose `l` the expected type fixes: omega runs with `?l` unassigned; drop `.le`
  when `k + l` is the goal's count exactly (`0 + 1` is defeq `1`).
- `call1`'s `unless` run: `unfold Plan.call1; simp [hk]; rfl`; the throwing branch `simp [.., err_bind_eq] at hr`.
- hNuT, hRdivT not closed here: they need unit 9's `Typed.fixBody` (any `Xs`) + `Typed.nuStep`, and
  `Pushes.ldivSelBody` + `Typed.funT4` (operands anywhere) for `ldivSelB ldivOfB`; with `Typed.canonTAny` (`nuB`'s
  `canonT top`, `rdivB`'s two `convB`) each is a few lines once both branches are merged.
