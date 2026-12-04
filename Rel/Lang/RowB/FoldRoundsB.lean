module

public import Rel.Lang.PlanSpecLam

@[expose] public section

/-! # `foldRoundsB` builds `Tab.foldRounds` -/

namespace Rel.Lang.Plan

open Rel Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`foldRoundsB` builds `Tab.foldRounds`**: the tables `R0`, `Q0`, `O0` hold `(rest0, P0, out0)`, the register `k` the
    round count `c`, `foldRounds` answers `Y` in `c` rounds: the build answers the registers of `Y`, in the form a
    `funV` / `funT` body is built in (`answerRegs`). The round enters as `FoldElseSpecFrom`, `FoldElseRuns`.
    Partial correctness: a failing `foldRounds` claims nothing. -/
theorem foldRoundsB_builds {base : Array Val} {K E V : Obj}
    {peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))}
    {step : Tab K V → Tab K E → Except String (Tab K V)} {peelB : TabB → Bld (TabB × TabB)}
    {stepB : TabB → TabB → Bld TabB} (hE : FoldElseSpecFrom I base peel step peelB stepB)
    (hpeel : ∀ r p, peel r = .ok p → r.WF → p.1.WF ∧ p.2.WF)
    (hstep : ∀ P el t, step P el = .ok t → P.WF → el.WF → t.WF)
    {R0 Q0 O0 : TabB}
    (hRk : ColsOf K R0.key) (hRv : ColsOf (.arr E) R0.val) (hQk : ColsOf K Q0.key) (hQv : ColsOf V Q0.val)
    (hOk : ColsOf K O0.key) (hOv : ColsOf V O0.val) (hrun : FoldElseRuns I peelB stepB R0 Q0 O0)
    {rest0 : Tab K (.arr E)} {P0 out0 Y : Tab K V} {fg : Array Fun × Array Fun} {rs : Array Val} {k : Nat} {c : USize}
    {P : TabB → Prop} (hQ : ∀ W : TabB, ColsOf K W.key → ColsOf V W.val → P W)
    (hbase : Extends base rs) (hfo : Ordered fg.1) (hIg : I fg) (hk : rs[k]? = some (.size c))
    (hR : TabHolds R0 rest0 rs) (hP : TabHolds Q0 P0 rs) (hO : TabHolds O0 out0 rs)
    (wR : rest0.WF) (wP : P0.WF) (wO : out0.WF)
    (hY : Tab.foldRounds peel step c.toNat rest0 P0 out0 = .ok Y) :
    ∃ fg1, Builds abiOf I fg fg1 (foldRoundsB peelB stepB k R0 Q0 O0 >>= answerRegs P) rs (tabVals Y).toArray := by
  have hA : tabsRegs [R0, Q0, O0] = Pure.pure (R0.regs ++ Q0.regs ++ O0.regs) := by rw [tabsRegs_eq]; simp
  rw [foldRoundsB_eq]
  simp only [hA, bind_assoc, pure_bind]
  obtain ⟨fg1, r, p, _, hL⟩ := foldLoop_builds_from hE hpeel hstep hRk hRv hQk hQv hOk hOv hrun hbase hfo hIg hk
    hR hP hO wR wP wO hY
  refine ⟨fg1, Builds.bind hL fun s xs hs => ?_⟩
  obtain ⟨R, Q, O, h3, cOk, cOv, hOo⟩ := three_read hRk hRv hQk hQv hOk hOv r p Y (holds_of_reg (hs ""))
  simp only [h3, pure_bind]
  exact Builds.answerRegs (P := P) (hQ _ cOk cOv) (tabsRegs_eq _) fun who => by
    simpa using reads_of (who := who) hOo

end Rel.Lang.Plan
