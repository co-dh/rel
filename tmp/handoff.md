# E9c handoff (worktree agent-a228328d6d23f08b8)

Piece 1 (hP : TabSpec (.prod A B) C Tab.pack packT of pairB_builds): NOT done. No `TabSpec ... Tab.pack` proof exists, pairB_builds
has no callers; it needs a new general packB_builds induction (large).

Piece 2 (nubB 2^63 guard): C side and Typed/Grows/Runs/Pushes done; builds green for those. Proof `nubB_builds` is NOT green.
- EmitC: `nubBoundB n` (guard on USize.decLt n 2^63, msg "nub: n rows at or past 2^63") then `nubFunB` (old body); `nubB := nubBoundB; nubFunB`.
- PlanSpec: moved up from Concat/Cross/Pack/Div so Gather can use them: Free + Free.pure/throw/bind/emit/emit1/lit/call1,
  Builds.bindF, Builds.bind1F, Grows.guard, Typed.guard, out_decLt(_not), Extends.exists_app. (Div lost Extends.exists_app: hunk conflict risk with E12.)
- Gather: litE/call1E/Builds.guardE moved from Cross, nubBoundB_builds, nubFunB_builds (old nubB_builds), new nubB_builds.
- Gather fails: `USize.toNat_pow` unknown (Gather ~1175). The fact `(2^63 : USize).toNat = 2^63` is FALSE on 32-bit, so it cannot be proved;
  every other builder carries `(h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)` as a premise.
- Fix: add `h63` premise to nubB_builds (use it in `rw [USize.lt_iff_toNat_lt, h63]; omega`), then to canonT_builds, coreflB_builds,
  compTB (CompSel:111) and every user of canonT_builds lacking it: PlanSpecComp:284, PlanSpecCorefl:121, PlanSpecDiv:89,91 (ldivB_builds,
  E12's file, has no h63 today), PlanSpecFix:494, PlanSpecUnion:110 (has h63). Alternative: put h63 into `CanPre` (all users destructure it).
- Not run: make pointfree listban axioms, compile-diff.
