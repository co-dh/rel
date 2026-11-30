module

public import Rel.Lang.PlanSpecFix
public import Rel.Lang.PlanSpecPackB
public import Rel.Lang.PlanSpecLoop

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `foldRoundsB` builds `Tab.foldRounds` (`foldB`'s loop)

`foldRoundsB peel step k R P O` is one `Plan.loop` whose state is the registers of the three tables, a round reading
them (`foldThree`), testing `P`'s count against `0`, and either answering the state as it is (`P` empty: the loop ends)
or running `foldElse`: `peel`, `step`, `packT` of each answer. `Builds.loop` runs the rounds by the invariant "`j`
rounds left, the state holds `(rest, P, out)`, `Tab.foldRounds j` answers `Y`". The else-branch enters as the spec
`FoldElseSpec` (it builds `foldNext`, the model's round), and as a plan-time fact `hOk` (`Builds.ite_true` needs the
branch it does not take to run): `peel`, `step`, `diffB`, `compB`, `unionB` are not built here. -/

namespace Rel.Lang.Plan

open Rel Rel.Kernel

/-- The three tables a fold's state registers `rs` hold. -/
def foldThree (rest P out : TabB) (rs : List Nat) : Bld (TabB × TabB × TabB) := do
  match (← tabsAt [rest, P, out] rs).1 with
  | [R, Q, O] => pure (R, Q, O)
  | Ts => throw s!"a fold's state: {Ts.length} tables, not three"

/-- A round's work where `Q` has a row: `peel R` the elements read now and the rest, `Q` becomes `step Q el`, `O` gains
    `Q − dom(el) Q`, both cut (`packT`); the registers of the new state. -/
def foldElse (peel : TabB → Bld (TabB × TabB)) (step : TabB → TabB → Bld TabB) (R Q O : TabB) : Bld (Array Nat) := do
  let (el, R') ← peel R
  let Q' ← packT (← step Q el)
  let O' ← packT (← unionB O (← diffB Q (← compB (← coreflB el.n el.key) Q)))
  return (← tabsRegs [R', Q', O']).toArray

/-- `foldRoundsB`'s round on the state registers `rs`. -/
def foldRound (peel : TabB → Bld (TabB × TabB)) (step : TabB → TabB → Bld TabB) (rest P out : TabB)
    (rs : Array Nat) : Bld (Array Nat × Nat) := do
  let (R, Q, O) ← foldThree rest P out rs.toList
  let e ← call1 (kernel% USize.decEq) #[Q.n, ← lit (.size 0)]
  let nx ← ite e (pure rs) (foldElse peel step R Q O)
  pure (nx, e)

def foldMsg : String := "Tab.foldRounds: rows still folding when the rounds ran out"

theorem foldRoundsB_eq (peel : TabB → Bld (TabB × TabB)) (step : TabB → TabB → Bld TabB) (k : Nat)
    (rest P out : TabB) : foldRoundsB peel step k rest P out = (do
      let i ← tabsRegs [rest, P, out]
      let s ← loop k i.toArray foldMsg (foldRound peel step rest P out)
      let t ← foldThree rest P out s.toList
      pure t.2.2) := rfl

/-- One table read from the registers `ps` at the head of `ps ++ rest`: of `T`'s shape, holding exactly `ps`. -/
theorem tabsAt_rest (T : TabB) (ps rest : List Nat) (hl : ps.length = T.regs.length) : ∃ V : TabB,
    tabsAt [T] (ps ++ rest) = Pure.pure ([V], rest) ∧ Cols.shape V.key = Cols.shape T.key ∧
      Cols.shape V.val = Cols.shape T.val ∧ V.regs = ps := by
  obtain ⟨A1, Y1, t1, -, hl1, t4⟩ := tab_spec T
  rw [tabsRegs_eq] at t1
  obtain rfl := pure_inj t1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hl1 ⊢
  obtain ⟨V, v1, v2, -, v4, v5⟩ := t4 ps rest (by simpa using hl)
  refine ⟨V, v1, v4, v5, ?_⟩
  rw [tabsRegs_eq] at v2; simpa using pure_inj v2

/-- Any registers as many as three tables have are read as tables of their shapes, holding them in order. -/
theorem tabsAt_three (T1 T2 T3 : TabB) (ps : List Nat) (hl : ps.length = T1.regs.length + T2.regs.length + T3.regs.length) :
    ∃ R Q O : TabB, foldThree T1 T2 T3 ps = Pure.pure (R, Q, O) ∧ Cols.shape R.key = Cols.shape T1.key ∧
      Cols.shape R.val = Cols.shape T1.val ∧ Cols.shape Q.key = Cols.shape T2.key ∧ Cols.shape Q.val = Cols.shape T2.val ∧
      Cols.shape O.key = Cols.shape T3.key ∧ Cols.shape O.val = Cols.shape T3.val ∧ ps = R.regs ++ Q.regs ++ O.regs ∧
      R.regs.length = T1.regs.length ∧ Q.regs.length = T2.regs.length ∧ O.regs.length = T3.regs.length := by
  obtain ⟨p1, p2, p3, rfl, e1, e2, e3⟩ : ∃ p1 p2 p3 : List Nat, ps = p1 ++ (p2 ++ p3) ∧ p1.length = T1.regs.length ∧
      p2.length = T2.regs.length ∧ p3.length = T3.regs.length :=
    ⟨ps.take T1.regs.length, (ps.drop T1.regs.length).take T2.regs.length, (ps.drop T1.regs.length).drop T2.regs.length,
      by rw [List.take_append_drop, List.take_append_drop], by simp; omega, by simp; omega, by simp; omega⟩
  obtain ⟨R, h1, hs1, hs2, hr⟩ := tabsAt_rest T1 p1 (p2 ++ p3) e1
  obtain ⟨Q, h2, hs3, hs4, hq⟩ := tabsAt_rest T2 p2 p3 e2
  obtain ⟨O, h3, hs5, hs6, ho⟩ := tabsAt_rest T3 p3 [] e3
  rw [List.append_nil] at h3
  have e : tabsAt [T1, T2, T3] (p1 ++ (p2 ++ p3)) = Pure.pure ([R, Q, O], []) := by
    rw [show [T1, T2, T3] = ([T1] ++ [T2]) ++ [T3] from rfl, tabsAt_append, tabsAt_append]
    simp only [h1, h2, h3, pure_bind]
    rfl
  refine ⟨R, Q, O, ?_, hs1, hs2, hs3, hs4, hs5, hs6, ?_, ?_, ?_, ?_⟩
  · unfold foldThree; rw [e]; simp [pure_bind]
  · rw [hr, hq, ho]; simp
  · rw [hr]; exact e1
  · rw [hq]; exact e2
  · rw [ho]; exact e3

end Rel.Lang.Plan
