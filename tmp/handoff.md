# DEN-G5 handoff (base 85b6777, no code change yet)

## Done
- (2) Bisect: TestFixCata and Test.AC are green at 757e1e0~1 (dedadf0) and red at 757e1e0 (DEN-S5c WIP: #rel_compile
  runs (n.x.s).plan). Same errors at 757e1e0 and at 85b6777 ("a leaf on demand ran with its domain unknown"), so
  90e69e5 and 1e65de2 did not introduce it (not built: their ancestor is already red). Logs:
  /data/tmp/job/deng5-bis-757e1e0.log, deng5-bis-757ac.log, deng5-bis-757p.log (parent, exit 0), deng5-head-1.log.

## Blocked: (1) division universe
- planAt does not drop universes: its ldiv/rdiv cases are homomorphic. The id id comes from reify
  (Rel/Lang/RelCompile.lean:1105-1115): Lean `R / S` is read as `Tm.rdiv R S .id .id` by `Tm.rdiv_den_id`.
- No plan rule can write uni for id and keep Tm.planAt_den: ldivDen R S U V = R\S ⊓ (R°⊤ ⊔ U°⊤V) (Den.lean:76-83);
  with U = V = 𝟙 it is R\S, with a universe it is cut.
- Instance: TestSymDiv, N = long, N.U = 0…3, S 100 = R 2 = ∅, so (2, 100) ∈ R / S (Lean def byDef), while the
  #guard rows (the build's run, cut to N.U) exclude it. byDef.den by plain = is false for the source as written.
- Class (pd-all.txt): TestSymDiv.byDef/sd, TestLiftDiv.rd₀ rd₁ ld₀ ld₁ rdMix₁, kernT2.ld rd pl plRan plOff, and the
  ldiv inside square.z, TestArcs.z₁-z₃, objVars.* (each also has a DEN-T3 difference first).
- No source spelling writes a division's universe: reify reads 4-argument ldivDen/rdivDen (RelCompile:1097-1104) but
  the Pre reader (RelCompile:464-466) and doc/rel-lean-subset.zh.typ:95 have only binary / ⧵. Design finding (a)
  (den-functor design §2.1): build supplies the universe silently. Needs the owner: a G spelling or option H.

## Found for (3), (4): same universe class
- (3) TestFixCata.y: prog.inc.s = ⦇ran(Λ(⊥) elems° ≫ elems), (s × 𝟙) cons⦈ʳ (nil := Λ ⊥ ≫ elems). Plan writes
  ran((lam ⊥ ≫ setify) ≫ elems): setComp rewrote Λ(⊥) elems° before the following elems was seen. Sound rewrite
  missing: lam S ≫ elems° ≫ elems = lam S (lamDen_elems, Laws/Elems.lean). Even with it, ran(lam ⊥) runs lam ⊥
  whole with no domain; build writes ran(uni ≫ nil) — a universe the source does not write.
- (4) fixpoints.c/cc/rxMu: build mu(uni ≫ (𝟙 ⊔ R X)), plan mu(𝟙 ⊔ R X); rs/rcs/rx: build uni ≫ star(R). The 𝟙 in
  the body needs a universe: same class. kernT2.fm: shapes equal, mu's w/n fields differ (reify writes
  "the μ of c.d", muCap): den ignores them; check whether the run cap differs.

## Left
- (3) fusion lam S ≫ elems° ≫ elems ⇒ lam S in Tm.compPlan (before setComp), with its _den/_WF cases.
- (5) classification of classes.txt groups: not started.
