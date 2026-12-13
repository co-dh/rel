# REL-NAT-FOLD part 2 handoff (worktree agent-a17b9522df7c5ac0d)

## Done (committed, amended into one commit)
- Rel/Lang/Laws/Prog.lean: foldP_iff, foldP_up (general UP of the parameterised fold on any carrier:
  X = foldP C <-> pi1° ≫ <pi2, X> = C), hyloL_up (hyloL's UP from hyloUP at foldrF A, given wf of c ∋ᶠ).
- Atom QAtomicType.nat (owner direction change, doc row 6'), Lean side: appended AFTER general, so no tag moves.
  Carrier .nat = Nat; QAtom.nat : UInt64; width 8; q code 7 (long: q has no unsigned type); Obj.nat abbrev
  (Run/Core.lean beside Obj.long); Obj.key/atomKeyAt nat = [x]; elWord nat = none at x >= 2^64; Csv reads/writes
  nat as unsigned decimal, refusing >= 2^64; Obj.flat excludes nat (infinite carrier; LamTotal.fin_carrier
  takes t ≠ .nat); orderKind .nat = none (no kernel sort/seen/asc on nat: key.rs has no unsigned 64-bit kind);
  ascOrd_some/atomKey_inj take t ≠ general ∧ t ≠ nat; OrdAt.ascOrd refutes nat; RepCanon/RepPull by-cases arms.
- Built green: lake build Rel.Kernel.Value Rel.Kernel.Dep.Val Rel.Kernel.Eval.Val Rel.Kernel.Sort Rel.Kernel.Cast
  Rel.Kernel.Db.Csv Rel.Run.Core Rel.Run.Cols Rel.ObjOrder Rel.Lang.Hom Rel.Run.Lang.Elab Rel.Run.Lang.Tm
  Rel.Lang.Laws.LamTotal Rel.Lang.Laws.MssShape Rel.Lang.MssScan Rel.RepCanon Rel.RepSums Rel.RepPull
  (log /data/tmp/job/natatom.log). Not yet built: the rest of Value's importers (Rel/Programs, tests).

## Blocker for the coordinator (Rust/encoder, not built)
- Kernel order on nat: crate/src/key.rs SK_BIT=0..SK_I8=8, SK_KEY = SK_KINDS_N = 9, so a new SK_U64 collides with
  SK_KEY unless renumbered; Scan.Kind indices (Rel/Kernel/Scan.lean:16-20) are those SK values.
- foR blocks: kwin.rs key_flip/dense_bits/range read base/maxv as i64; a nat block holding words on both sides of
  2^63 needs an unsigned min/max in the Coc writer and Enc.WF. Enc.NoMin: word 2^63 is a legal nat value.

- NatFold.lean on Nat (natN/natSucc route dropped): natC := (junc (graph fun _ => 0) (graph Nat.succ))° on Obj.nat,
  natWf by Nat.strongRecOn, natDen/natUP on .nat, natDen_iff (pointwise 0 / m+1 equations).
- Hom.lean: def nat deleted; foldN : Obj.nat ⟶ B, foldNP : Obj.nat × P ⟶ B; attribute [rel law] Obj.nat.
  Den.lean: succOn (.atom .nat) = graph Nat.succ.
- Prog.lean: foldNP_iff (pointwise, from foldP_iff + natDen_iff) and foldNP_up (AOP UP:
  h = ⦇e,S⦈ₚ <-> ({((),0)} × 𝟙) ≫ h = e ∧ (succ 𝟙 × 𝟙) ≫ h = ⟨h, π₂⟩ ≫ S); foldP_hyloUP deleted.
- Prelude/Lean.lean: drop, take : Obj.nat × A.L ⟶ A.L (no negative n).
- Built green: Prog, Prelude.Lean, NatFold and every importer of succOn/succ/flat/fin_carrier/ascOrd_some
  (log /data/tmp/job/natwide.log). Gates on the edited modules: pointfree 0; listban the same 19 names as main.

## Left
1. Step 2 (run): Env.foldOver uses Elab 982,2185,2222,2226,2227,2712, Expand 1170; alphaView Elab ~2046 returns
   [0, succ] for Obj.nat; GenK counted loop modelled on GenK.foldI via Tab.foldRounds (Rel/Run/Fix.lean:73);
   never GenK.hylo. drop(10^9, []) runs 10^9 rounds by design.
3. Step 3/4: grammar token ⦈ₚ, Source.lean take/drop rows, REL_CALC_EMIT regen; callers with long n cast to nat
   (Kernel/Cast castOK .i64 .nat, no image on negatives); negative-n callers rewritten with snoc°≫π₂ etc.
   (Edit, Frame, FrameGroup, ListFix, frame tests, TestFrameUnbounded, Test/TakeDrop, PreludeTakeDrop);
   delete frame Take(-k).
