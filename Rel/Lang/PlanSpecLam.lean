module

public import Rel.Lang.PlanSpecFix
public import Rel.Lang.PlanSpecPackB
public import Rel.Lang.PlanSpecLoop
public import Rel.Lang.PlanSpecCross
public import Rel.Lang.PlanSpecLdivSel
public import Rel.Lang.PlanSpecCorefl
public import Rel.Lang.PlanSpecBitsWin
public import Rel.Lang.PlanSpecBlocks
public import Rel.Lang.PlanSpecInj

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

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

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

variable {K E V : Obj}

/-- `Tab.foldRounds`' round where `P` has a row, as a function: `peel` the elements read now, `step` the values, `out`
    gains `P − dom(el) P`, both cut (`pack`). -/
def foldNext (peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E)))
    (step : Tab K V → Tab K E → Except String (Tab K V)) (rest : Tab K (.arr E)) (P out : Tab K V) :
    Except String (Tab K (.arr E) × Tab K V × Tab K V) := do
  let (el, rest') ← peel rest
  pure (rest', ← (← step P el).pack, ← (← out.union (← P.diff (← (← el.dom).comp P))).pack)

theorem foldRounds_succ {peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))}
    {step : Tab K V → Tab K E → Except String (Tab K V)} {f : Nat} {rest : Tab K (.arr E)} {P out : Tab K V}
    (hP : (P.n == 0) = false) : Tab.foldRounds peel step (f + 1) rest P out =
      (foldNext peel step rest P out >>= fun s => Tab.foldRounds peel step f s.1 s.2.1 s.2.2) := by
  simp [Tab.foldRounds, hP, foldNext, bind_assoc]

/-- A fold's state `(rest, P, out)` as the values of its registers. -/
abbrev stateVals (a : Tab K (.arr E)) (b c : Tab K V) : Array Val := (tabVals a ++ tabVals b ++ tabVals c).toArray

/-- **A round keeps `Tab.WF`** where `peel` and `step` do (`foldRounds_wf`'s round: `step`, `∪`, `−`, `≫`, `dom`,
    `pack` of well-formed tables). -/
theorem foldNext_wf {peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))}
    {step : Tab K V → Tab K E → Except String (Tab K V)}
    (hpeel : ∀ r p, peel r = .ok p → r.WF → p.1.WF ∧ p.2.WF)
    (hstep : ∀ P el t, step P el = .ok t → P.WF → el.WF → t.WF) {rest rest' : Tab K (.arr E)} {P out P' out' : Tab K V}
    (h : foldNext peel step rest P out = .ok (rest', P', out')) (hr : rest.WF) (hP : P.WF) (hw : out.WF) :
    rest'.WF ∧ P'.WF ∧ out'.WF := by
  unfold foldNext at h
  obtain ⟨⟨el, r1⟩, hp, h⟩ := except_bind_ok h
  obtain ⟨s1, hs1, h⟩ := except_bind_ok h
  obtain ⟨s2, hs2, h⟩ := except_bind_ok h
  obtain ⟨d, hd, h⟩ := except_bind_ok h
  obtain ⟨c, hc, h⟩ := except_bind_ok h
  obtain ⟨x, hx, h⟩ := except_bind_ok h
  obtain ⟨u, hu, h⟩ := except_bind_ok h
  obtain ⟨o, ho, h⟩ := except_bind_ok h
  obtain ⟨wel, wr⟩ := hpeel _ _ hp hr
  cases h
  exact ⟨wr, Tab.pack_wf hs2 (hstep _ _ _ hs1 hP wel),
    Tab.pack_wf ho (Tab.union_wf hu hw (Tab.diff_wf hx hP (Tab.comp_wf hc (Tab.dom_wf hd wel) hP)))⟩

/-- **`foldElse` builds `foldNext`**: where the tables `R`, `Q`, `O` hold the well-formed `(rest, P, out)` and `P` has
    a row, the registers `foldElse` answers hold the next state. The owed spec: `peelB`, `stepB`, `packT`, `unionB`,
    `diffB`, `compB`, `coreflB`; the kernels they call need `Tab.WF` (`packT_tabSpecWF`), which `foldNext_wf` keeps. -/
def FoldElseSpec (I : Array Fun × Array Fun → Prop) (peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E)))
    (step : Tab K V → Tab K E → Except String (Tab K V)) (peelB : TabB → Bld (TabB × TabB))
    (stepB : TabB → TabB → Bld TabB) : Prop :=
  ∀ {rest rest' : Tab K (.arr E)} {P out P' out' : Tab K V} {R Q O : TabB} {fg : Array Fun × Array Fun}
    {rs : Array Val}, ColsOf K R.key → ColsOf (.arr E) R.val → ColsOf K Q.key → ColsOf V Q.val → ColsOf K O.key →
    ColsOf V O.val → TabHolds R rest rs → TabHolds Q P rs → TabHolds O out rs → rest.WF → P.WF → out.WF →
    (P.n == 0) = false → foldNext peel step rest P out = .ok (rest', P', out') → Ordered fg.1 → I fg →
    ∃ fg', Builds abiOf I fg fg' (foldElse peelB stepB R Q O) rs (stateVals rest' P' out')

/-- The round can read an enclosing environment held in `base`. -/
def FoldElseSpecFrom (I : Array Fun × Array Fun → Prop) (base : Array Val) (peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E)))
    (step : Tab K V → Tab K E → Except String (Tab K V)) (peelB : TabB → Bld (TabB × TabB))
    (stepB : TabB → TabB → Bld TabB) : Prop :=
  ∀ {rest rest' : Tab K (.arr E)} {P out P' out' : Tab K V} {R Q O : TabB} {fg : Array Fun × Array Fun}
    {rs : Array Val}, Extends base rs → ColsOf K R.key → ColsOf (.arr E) R.val → ColsOf K Q.key → ColsOf V Q.val → ColsOf K O.key →
    ColsOf V O.val → TabHolds R rest rs → TabHolds Q P rs → TabHolds O out rs → rest.WF → P.WF → out.WF →
    (P.n == 0) = false → foldNext peel step rest P out = .ok (rest', P', out') → Ordered fg.1 → I fg →
    ∃ fg', Builds abiOf I fg fg' (foldElse peelB stepB R Q O) rs (stateVals rest' P' out')

/-- The plan-time fact `Builds.ite_true` needs of the branch not taken: `foldElse` on tables of the shapes of the state
    runs, from any counter and any `Ordered` functions, answering as many registers as the state has. -/
def FoldElseRuns (I : Array Fun × Array Fun → Prop) (peelB : TabB → Bld (TabB × TabB)) (stepB : TabB → TabB → Bld TabB) (R0 Q0 O0 : TabB) : Prop :=
  ∀ (R Q O : TabB), Cols.shape R.key = Cols.shape R0.key → Cols.shape R.val = Cols.shape R0.val →
    Cols.shape Q.key = Cols.shape Q0.key → Cols.shape Q.val = Cols.shape Q0.val → Cols.shape O.key = Cols.shape O0.key →
    Cols.shape O.val = Cols.shape O0.val → ∀ (m : Nat) (fg : Array Fun × Array Fun), Ordered fg.1 →
    ∃ re je n' fg2, (foldElse peelB stepB R Q O).run (#[], m, fg.1, fg.2, fun _ => Pure.pure none) =
      .ok (re, je, n', fg2.1, fg2.2, fun _ => Pure.pure none) ∧
      re.size = (R0.regs ++ Q0.regs ++ O0.regs).length ∧ (∃ a, fg2.1 = fg.1 ++ a) ∧ GExt I fg fg2

/-- `foldRound` after its three tables are read: the bit `Q.n = 0`, then the state or the next one. -/
def foldTail (peel : TabB → Bld (TabB × TabB)) (step : TabB → TabB → Bld TabB) (R Q O : TabB) (ps : Array Nat) :
    Bld (Array Nat) := do
  let e ← call1 (kernel% USize.decEq) #[Q.n, ← lit (.size 0)]
  let nx ← ite e (pure ps) (foldElse peel step R Q O)
  pure (nx.push e)

theorem foldRound_map (peel : TabB → Bld (TabB × TabB)) (step : TabB → TabB → Bld TabB) (R0 Q0 O0 : TabB)
    (ps : Array Nat) : (fun p => p.1.push p.2) <$> foldRound peel step R0 Q0 O0 ps =
      (foldThree R0 Q0 O0 ps.toList >>= fun t => foldTail peel step t.1 t.2.1 t.2.2 ps : Bld (Array Nat)) := by
  simp [foldRound, foldTail, ← bind_pure_comp]

/-- `call1 decEq` of two registers holding counts `x`, `y`, the builder after it reading the bit in a register one past
    `rs` (`decEq_builds` for a continuation that grows the functions). -/
theorem decEq_builds' {fg fg' : Array Fun × Array Fun} {rs : Array Val} {a b : Nat} {x y : USize}
    (ha : rs[a]? = some (.size x)) (hb : rs[b]? = some (.size y)) {c : Nat → Bld (Array Nat)} {out : Array Val}
    (hc : Builds abiOf I fg fg' (c rs.size) (rs.push (.bit (decide (x = y)))) out) :
    Builds abiOf I fg fg' (call1 (kernel% USize.decEq) #[a, b] >>= c) rs out := by
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  refine Builds.call1 (v := .bit (decide (x = y))) (by abiK) rfl
    (reads_of (l := [a, b]) (vs := [.size x, .size y]) (by simp [ha, hb])) ?_ rfl hc
  simp [arg, hsz, Out.out]; rfl

/-- The register `e` holding the bit, then `pure (nx.push e)`: the answer registers hold `o` and the bit. -/
theorem push_bit_builds {fg : Array Fun × Array Fun} {R : Array Val} {nx : Array Nat} {o : Array Val} {e : Nat}
    {b : Bool} (hnx : ∀ who, nx.mapM (reg R who) = .ok o) (he : R[e]? = some (.bit b)) :
    Builds abiOf I fg fg (Pure.pure (nx.push e)) R (o.push (.bit b)) := by
  refine Builds.pure fun who => ?_
  have hl : (nx.toList ++ [e]).mapM (fun x => R[x]?) = some (o.toList ++ [.bit b]) := by
    rw [List.mapM_append, holds_of_reg (hnx "")]; simp [he]
  have h := reads_of (who := who) hl
  have e1 : ∀ {α : Type} (a : Array α) (x : α), (a.toList ++ [x]).toArray = a.push x := fun a x =>
    Array.ext' (by simp)
  rwa [e1, e1] at h

/-- **A round where `Q` is empty** (the loop's last): the state registers `ps` hold `sv`, the bit is `true` and the
    answer is the state itself; the branch not taken only has to run (`hrun`). -/
theorem foldTail_true {peelB : TabB → Bld (TabB × TabB)} {stepB : TabB → TabB → Bld TabB} {R Q O : TabB}
    {p : Tab K V} {rs sv : Array Val} {ps : Array Nat} {fg : Array Fun × Array Fun} (hQ : TabHolds Q p rs)
    (hp : p.n = 0) (hps : ps.toList.mapM (fun i => rs[i]?) = some sv.toList) (hfo : Ordered fg.1)
    (hrun : ∀ (m : Nat) (fg : Array Fun × Array Fun), Ordered fg.1 → ∃ re je n' fg2,
      (foldElse peelB stepB R Q O).run (#[], m, fg.1, fg.2, fun _ => Pure.pure none) =
        .ok (re, je, n', fg2.1, fg2.2, fun _ => Pure.pure none) ∧ re.size = ps.size ∧
        (∃ a, fg2.1 = fg.1 ++ a) ∧ GExt I fg fg2) :
    ∃ fg', Builds abiOf I fg fg' (foldTail peelB stepB R Q O ps) rs (sv.push (.bit true)) := by
  obtain ⟨re, je, n', fg2, hre, hsz, ha, hg⟩ := hrun (rs.size + 2) fg hfo
  have hpsz : ps.size = sv.size := by simpa using mapM_get_length hps
  refine ⟨fg2, ?_⟩
  unfold foldTail
  refine Builds.lit (decEq_builds' (x := p.n) (y := 0) (get_push hQ.count) (by simp) ?_)
  have hd : decide (p.n = 0) = true := by simpa using hp
  have hr : ((rs.push (.size 0)).push (.bit (decide (p.n = 0))))[(rs.push (.size 0)).size]? = some (.bit true) := by
    rw [Array.getElem?_push_size, hd]
  refine Builds.bind (Builds.ite_true hr (Builds.pure fun who => ?_) (je := je) (n' := n') (re' := re) ?_ ?_ ⟨ha, hg⟩)
    fun nx xs hnx => push_bit_builds hnx (get_app hr)
  · simpa using reads_of (who := who) (mapM_extends (fun h => get_push (get_push h)) hps)
  · simpa using hre
  · simp [hsz, hpsz]

/-- **A round where `Q` has a row**: the else-branch builds the next state `sv'` (`hE`), the bit is `false`. -/
theorem foldTail_false_from {base : Array Val} {peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))}
    {step : Tab K V → Tab K E → Except String (Tab K V)} {peelB : TabB → Bld (TabB × TabB)}
    {stepB : TabB → TabB → Bld TabB} (hE : FoldElseSpecFrom I base peel step peelB stepB) {R Q O : TabB}
    {rest rest' : Tab K (.arr E)} {p o' p' o'' : Tab K V} {rs : Array Val} {ps : Array Nat}
    {fg : Array Fun × Array Fun} (hbase : Extends base rs) (hRk : ColsOf K R.key) (hRv : ColsOf (.arr E) R.val) (hQk : ColsOf K Q.key)
    (hQv : ColsOf V Q.val) (hOk : ColsOf K O.key) (hOv : ColsOf V O.val) (hR : TabHolds R rest rs)
    (hQ : TabHolds Q p rs) (hO : TabHolds O o' rs) (wr : rest.WF) (wp : p.WF) (wo : o'.WF) (hp : p.n ≠ 0)
    (hps : ps.toList.mapM (fun i => rs[i]?) = some (stateVals rest p o').toList)
    (hn : foldNext peel step rest p o' = .ok (rest', p', o'')) (hfo : Ordered fg.1) (hIg : I fg)
    (hs : ps.size = (stateVals rest' p' o'').size) :
    ∃ fg', Builds abiOf I fg fg' (foldTail peelB stepB R Q O ps) rs ((stateVals rest' p' o'').push (.bit false)) := by
  have hext : Extends rs ((rs.push (.size 0)).push (.bit (decide (p.n = 0)))) := fun h => get_push (get_push h)
  have hd : decide (p.n = 0) = false := by simpa using hp
  have hr : ((rs.push (.size 0)).push (.bit (decide (p.n = 0))))[(rs.push (.size 0)).size]? = some (.bit false) := by
    rw [Array.getElem?_push_size, hd]
  obtain ⟨fg2, hB⟩ := hE (fun h => hext (hbase h)) hRk hRv hQk hQv hOk hOv (mapM_extends hext hR) (mapM_extends hext hQ) (mapM_extends hext hO) wr wp wo
    (by simpa using hp) hn hfo hIg
  refine ⟨fg2, ?_⟩
  unfold foldTail
  refine Builds.lit (decEq_builds' (x := p.n) (y := 0) (get_push hQ.count) (by simp) ?_)
  refine Builds.bind (Builds.ite_false hr (jt := #[]) (n' := ((rs.push (.size 0)).push (.bit (decide (p.n = 0)))).size) (rt := ps) ?_ hB ?_ ⟨⟨#[], by simp⟩, GExt.refl _⟩)
    fun nx xs hnx => push_bit_builds hnx (get_app hr)
  · simp [StateT.run_pure]; rfl
  · simpa using hs

theorem foldTail_false {peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))}
    {step : Tab K V → Tab K E → Except String (Tab K V)} {peelB : TabB → Bld (TabB × TabB)}
    {stepB : TabB → TabB → Bld TabB} (hE : FoldElseSpec I peel step peelB stepB) {R Q O : TabB}
    {rest rest' : Tab K (.arr E)} {p o' p' o'' : Tab K V} {rs : Array Val} {ps : Array Nat}
    {fg : Array Fun × Array Fun} (hRk : ColsOf K R.key) (hRv : ColsOf (.arr E) R.val) (hQk : ColsOf K Q.key)
    (hQv : ColsOf V Q.val) (hOk : ColsOf K O.key) (hOv : ColsOf V O.val) (hR : TabHolds R rest rs)
    (hQ : TabHolds Q p rs) (hO : TabHolds O o' rs) (wr : rest.WF) (wp : p.WF) (wo : o'.WF) (hp : p.n ≠ 0)
    (hps : ps.toList.mapM (fun i => rs[i]?) = some (stateVals rest p o').toList)
    (hn : foldNext peel step rest p o' = .ok (rest', p', o'')) (hfo : Ordered fg.1) (hIg : I fg)
    (hs : ps.size = (stateVals rest' p' o'').size) :
    ∃ fg', Builds abiOf I fg fg' (foldTail peelB stepB R Q O ps) rs ((stateVals rest' p' o'').push (.bit false)) := by
  have hE' : FoldElseSpecFrom I #[] peel step peelB stepB := by
    intro rest rest' P out P' out' R Q O fg rs _
    exact @hE rest rest' P out P' out' R Q O fg rs
  exact foldTail_false_from hE' (by simp [Extends]) hRk hRv hQk hQv hOk hOv hR hQ hO wr wp wo hp hps hn hfo hIg hs

/-- **The state registers `rs0 ++ stateVals r p o'` hold the three tables**: `foldThree` (in the round, on the registers
    `range' rs0.size`) reads tables `R`, `Q`, `O` of the shapes of `R0`, `Q0`, `O0` holding `r`, `p`, `o'`. -/
theorem three_holds {R0 Q0 O0 : TabB} (hRk : ColsOf K R0.key) (hRv : ColsOf (.arr E) R0.val) (hQk : ColsOf K Q0.key)
    (hQv : ColsOf V Q0.val) (hOk : ColsOf K O0.key) (hOv : ColsOf V O0.val) (rs0 : Array Val) (r : Tab K (.arr E))
    (p o' : Tab K V) : ∃ R Q O : TabB, foldThree R0 Q0 O0 (List.range' rs0.size (stateVals r p o').size) = Pure.pure (R, Q, O) ∧
      ColsOf K R.key ∧ ColsOf (.arr E) R.val ∧ ColsOf K Q.key ∧ ColsOf V Q.val ∧ ColsOf K O.key ∧ ColsOf V O.val ∧
      Cols.shape R.key = Cols.shape R0.key ∧ Cols.shape R.val = Cols.shape R0.val ∧ Cols.shape Q.key = Cols.shape Q0.key ∧
      Cols.shape Q.val = Cols.shape Q0.val ∧ Cols.shape O.key = Cols.shape O0.key ∧ Cols.shape O.val = Cols.shape O0.val ∧
      TabHolds R r (rs0 ++ stateVals r p o') ∧ TabHolds Q p (rs0 ++ stateVals r p o') ∧
      TabHolds O o' (rs0 ++ stateVals r p o') := by
  have hl : (List.range' rs0.size (stateVals r p o').size).length =
      R0.regs.length + Q0.regs.length + O0.regs.length := by
    simp [stateVals, TabB.regs_length hRk hRv r, TabB.regs_length hQk hQv p, TabB.regs_length hOk hOv o']; omega
  obtain ⟨R, Q, O, h3, s1, s2, s3, s4, s5, s6, hps, l1, l2, l3⟩ :=
    tabsAt_three R0 Q0 O0 (List.range' rs0.size (stateVals r p o').size) hl
  have hm := mapM_range_append rs0 (stateVals r p o').toList
  rw [Array.length_toList, hps] at hm
  have hR : R.regs.length = (tabVals r).length := TabB.regs_length (ColsOf.shape _ hRk s1) (ColsOf.shape _ hRv s2) r
  have hQ : Q.regs.length = (tabVals p).length := TabB.regs_length (ColsOf.shape _ hQk s3) (ColsOf.shape _ hQv s4) p
  simp only [] at hm
  rw [List.append_assoc, List.append_assoc] at hm
  obtain ⟨m1, m23⟩ := mapM_split hR hm
  obtain ⟨m2, m3⟩ := mapM_split hQ m23
  refine ⟨R, Q, O, h3, ColsOf.shape _ hRk s1, ColsOf.shape _ hRv s2, ColsOf.shape _ hQk s3, ColsOf.shape _ hQv s4,
    ColsOf.shape _ hOk s5, ColsOf.shape _ hOv s6, s1, s2, s3, s4, s5, s6, ?_, ?_, ?_⟩
  · simpa [TabHolds, stateVals] using m1
  · simpa [TabHolds, stateVals] using m2
  · simpa [TabHolds, stateVals] using m3

/-- **The loop of `foldRoundsB` builds `Tab.foldRounds`**: the tables `R0`, `Q0`, `O0` hold `(rest0, P0, out0)` in `rs0`,
    the register `k` the round count `c`, `foldRounds` answers `Y` in `c` rounds: the loop answers the registers of a
    state whose `P` is empty and whose `out` is `Y`. -/
theorem foldLoop_builds_from {base : Array Val} {peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))}
    {step : Tab K V → Tab K E → Except String (Tab K V)} {peelB : TabB → Bld (TabB × TabB)}
    {stepB : TabB → TabB → Bld TabB} (hE : FoldElseSpecFrom I base peel step peelB stepB)
    (hpeel : ∀ r p, peel r = .ok p → r.WF → p.1.WF ∧ p.2.WF) (hstep : ∀ P el t, step P el = .ok t → P.WF → el.WF → t.WF)
    {R0 Q0 O0 : TabB}
    (hRk : ColsOf K R0.key) (hRv : ColsOf (.arr E) R0.val) (hQk : ColsOf K Q0.key) (hQv : ColsOf V Q0.val)
    (hOk : ColsOf K O0.key) (hOv : ColsOf V O0.val) (hrun : FoldElseRuns I peelB stepB R0 Q0 O0)
    {rest0 : Tab K (.arr E)} {P0 out0 Y : Tab K V} {fg : Array Fun × Array Fun} {rs0 : Array Val} {k : Nat} {c : USize}
    (hbase : Extends base rs0) (hfo : Ordered fg.1) (hIg : I fg) (hk : rs0[k]? = some (.size c)) (hR : TabHolds R0 rest0 rs0) (hP : TabHolds Q0 P0 rs0)
    (hO : TabHolds O0 out0 rs0) (wR : rest0.WF) (wP : P0.WF) (wO : out0.WF)
    (hY : Tab.foldRounds peel step c.toNat rest0 P0 out0 = .ok Y) :
    ∃ (fg1 : Array Fun × Array Fun) (r : Tab K (.arr E)) (p : Tab K V), p.n = 0 ∧ Builds abiOf I fg fg1
      (loop k (R0.regs ++ Q0.regs ++ O0.regs).toArray foldMsg (foldRound peelB stepB R0 Q0 O0)) rs0 (stateVals r p Y) := by
  have hX : ∀ (r : Tab K (.arr E)) (p o' : Tab K V),
      (R0.regs ++ Q0.regs ++ O0.regs).length = (stateVals r p o').size := fun r p o' => by
    simp [stateVals, TabB.regs_length hRk hRv r, TabB.regs_length hQk hQv p, TabB.regs_length hOk hOv o']
  let Iv : Nat → Array Val → Prop := fun j s => ∃ (r : Tab K (.arr E)) (p o' : Tab K V), s = stateVals r p o' ∧ r.WF ∧ p.WF ∧ o'.WF ∧ Tab.foldRounds peel step j r p o' = .ok Y
  have hround : ∀ j (s : Array Val), Iv (j + 1) s → ∃ (s' : Array Val) (bt : Bool) (fg' : Array Fun × Array Fun),
      s'.size = (R0.regs ++ Q0.regs ++ O0.regs).length ∧
      (if bt then ∃ (r : Tab K (.arr E)) (p : Tab K V), p.n = 0 ∧ s' = stateVals r p Y else Iv j s') ∧ Builds abiOf I fg fg'
        ((fun p => p.1.push p.2) <$> foldRound peelB stepB R0 Q0 O0 (List.range' rs0.size (R0.regs ++ Q0.regs ++ O0.regs).length).toArray)
        (rs0 ++ s) (s'.push (.bit bt)) := by
    rintro j s ⟨r, p, o', rfl, wr, wp, wo, hf⟩
    obtain ⟨R, Q, O, h3, cRk, cRv, cQk, cQv, cOk, cOv, e1, e2, e3, e4, e5, e6, hRr, hQq, hOo⟩ :=
      three_holds hRk hRv hQk hQv hOk hOv rs0 r p o'
    have hps : (List.range' rs0.size (R0.regs ++ Q0.regs ++ O0.regs).length).mapM (fun i => (rs0 ++ stateVals r p o')[i]?) =
        some (stateVals r p o').toList := by
      have h := mapM_range_append rs0 (stateVals r p o').toList
      rw [Array.toArray_toList, Array.length_toList, ← hX r p o'] at h
      exact h
    have h3' : foldThree R0 Q0 O0 (List.range' rs0.size (R0.regs ++ Q0.regs ++ O0.regs).length) = Pure.pure (R, Q, O) := by
      rw [hX r p o']; exact h3
    rw [foldRound_map]
    simp only [h3', pure_bind]
    by_cases hp : p.n = 0
    · have hb : (p.n == 0) = true := by simpa using hp
      simp [Tab.foldRounds, hb] at hf
      obtain rfl := Except.ok.inj hf
      obtain ⟨fg', hB⟩ := foldTail_true (peelB := peelB) (stepB := stepB) (R := R) (Q := Q) (O := O)
        (sv := stateVals r p o') (ps := (List.range' rs0.size (R0.regs ++ Q0.regs ++ O0.regs).length).toArray) hQq hp
        (by simpa using hps) hfo fun m fg2 hfo2 => by
          obtain ⟨re, je, n', fg3, h, hs, ha, hg⟩ := hrun R Q O e1 e2 e3 e4 e5 e6 m fg2 hfo2
          exact ⟨re, je, n', fg3, h, by simpa using hs, ha, hg⟩
      exact ⟨_, true, fg', (hX r p o').symm, ⟨r, p, hp, rfl⟩, hB⟩
    · have hb : (p.n == 0) = false := by simpa using hp
      rw [foldRounds_succ hb] at hf
      obtain ⟨⟨r', p', o''⟩, hn, hf'⟩ := except_bind_ok hf
      obtain ⟨fg', hB⟩ := foldTail_false_from hE (ps := (List.range' rs0.size (R0.regs ++ Q0.regs ++ O0.regs).length).toArray) (fun h => get_app (hbase h)) cRk cRv cQk cQv cOk cOv hRr hQq hOo wr wp wo hp (by simpa using hps) hn hfo hIg
        (by rw [List.size_toArray, List.length_range']; exact hX r' p' o'')
      obtain ⟨wr', wp', wo'⟩ := foldNext_wf hpeel hstep hn wr wp wo
      exact ⟨_, false, fg', (hX r' p' o'').symm, ⟨r', p', o'', rfl, wr', wp', wo', hf'⟩, hB⟩
  obtain ⟨j0, hj0⟩ : ∃ j, c.toNat = j + 1 := by
    rcases hc : c.toNat with _ | j
    · rw [hc] at hY; simp [Tab.foldRounds] at hY
    · exact ⟨j, rfl⟩
  obtain ⟨s1, bt1, fg1, hs1, -, hB1⟩ := hround j0 _ (show Iv (j0 + 1) (stateVals rest0 P0 out0) from ⟨_, _, _, rfl, wR, wP, wO, hj0 ▸ hY⟩)
  have hinit : (R0.regs ++ Q0.regs ++ O0.regs).mapM (fun i => rs0[i]?) = some (stateVals rest0 P0 out0).toList := by
    rw [List.mapM_append, List.mapM_append, hR, hP, hO]; simp
  obtain ⟨o, ⟨r, p, hp, rfl⟩, hB⟩ := Builds.loop (abi := abiOf) (Iv := Iv)
    (J := fun o => ∃ (r : Tab K (.arr E)) (p : Tab K V), p.n = 0 ∧ o = stateVals r p Y) (init := (R0.regs ++ Q0.regs ++ O0.regs).toArray) (msg := foldMsg)
    (fg := fg) (fg1 := fg1) (b := foldRound peelB stepB R0 Q0 O0) (c := c) (rs := rs0) (s₀ := stateVals rest0 P0 out0) hk
    (reads_of hinit) ⟨_, _, _, rfl, wR, wP, wO, hY⟩ (fun s ⟨r, p, o', _, _, _, _, h⟩ => by simp [Tab.foldRounds] at h) fun j s hsz hI => by
      obtain ⟨s', bt, fg', hs', hc', hB'⟩ := hround j s hI
      obtain rfl : fg' = fg1 := Builds.fg_unique hB' hB1 (by
        obtain ⟨r, p, o', rfl, -, -, -, -⟩ := hI
        rw [Array.size_append, Array.size_append, ← hX r p o', ← hX rest0 P0 out0])
      exact ⟨s', bt, by simpa using hs', hc', by simpa using hB'⟩
  exact ⟨fg1, r, p, hp, hB⟩

/-! ### `foldB`: `foldRoundsB` from the cross, the diagonal and the empty table, as one plan function -/

theorem foldLoop_builds {peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))}
    {step : Tab K V → Tab K E → Except String (Tab K V)} {peelB : TabB → Bld (TabB × TabB)}
    {stepB : TabB → TabB → Bld TabB} (hE : FoldElseSpec I peel step peelB stepB)
    (hpeel : ∀ r p, peel r = .ok p → r.WF → p.1.WF ∧ p.2.WF) (hstep : ∀ P el t, step P el = .ok t → P.WF → el.WF → t.WF)
    {R0 Q0 O0 : TabB}
    (hRk : ColsOf K R0.key) (hRv : ColsOf (.arr E) R0.val) (hQk : ColsOf K Q0.key) (hQv : ColsOf V Q0.val)
    (hOk : ColsOf K O0.key) (hOv : ColsOf V O0.val) (hrun : FoldElseRuns I peelB stepB R0 Q0 O0)
    {rest0 : Tab K (.arr E)} {P0 out0 Y : Tab K V} {fg : Array Fun × Array Fun} {rs0 : Array Val} {k : Nat} {c : USize}
    (hfo : Ordered fg.1) (hIg : I fg) (hk : rs0[k]? = some (.size c)) (hR : TabHolds R0 rest0 rs0) (hP : TabHolds Q0 P0 rs0)
    (hO : TabHolds O0 out0 rs0) (wR : rest0.WF) (wP : P0.WF) (wO : out0.WF)
    (hY : Tab.foldRounds peel step c.toNat rest0 P0 out0 = .ok Y) :
    ∃ (fg1 : Array Fun × Array Fun) (r : Tab K (.arr E)) (p : Tab K V), p.n = 0 ∧ Builds abiOf I fg fg1
      (loop k (R0.regs ++ Q0.regs ++ O0.regs).toArray foldMsg (foldRound peelB stepB R0 Q0 O0)) rs0 (stateVals r p Y) := by
  have hE' : FoldElseSpecFrom I #[] peel step peelB stepB := by
    intro rest rest' P out P' out' R Q O fg rs _
    exact @hE rest rest' P out P' out' R Q O fg rs
  exact foldLoop_builds_from hE' hpeel hstep hRk hRv hQk hQv hOk hOv hrun (by simp [Extends]) hfo hIg hk hR hP hO wR wP wO hY

theorem Grows.foldThree (rest P out : TabB) (rs : List Nat) : Grows I (foldThree rest P out rs) := by
  unfold Plan.foldThree
  refine (Grows.tabsAt _ _).bind fun r => ?_
  split
  · exact Grows.pure _
  · exact Grows.throw _

/-- Registers as many as three tables have, all `≥ m`, are read as three tables whose registers are `≥ m`. -/
theorem foldThree_ge {m : Nat} {T1 T2 T3 : TabB} {ps : List Nat}
    (hl : ps.length = T1.regs.length + T2.regs.length + T3.regs.length) (hps : AllGe m ps) :
    ∃ R Q O : TabB, foldThree T1 T2 T3 ps = Pure.pure (R, Q, O) ∧ AllGe m R.regs ∧ AllGe m Q.regs ∧ AllGe m O.regs := by
  obtain ⟨R, Q, O, h, -, -, -, -, -, -, hp, -⟩ := tabsAt_three T1 T2 T3 ps hl
  refine ⟨R, Q, O, h, fun a ha => hps a ?_, fun a ha => hps a ?_, fun a ha => hps a ?_⟩ <;> rw [hp] <;> simp [ha]

theorem Grows.foldRoundsB {peelB : TabB → Bld (TabB × TabB)} {stepB : TabB → TabB → Bld TabB}
    (hGe : ∀ R Q O, Grows I (foldElse peelB stepB R Q O)) (k : Nat) (rest P out : TabB) :
    Grows I (foldRoundsB peelB stepB k rest P out) := by
  rw [foldRoundsB_eq]
  refine (Grows.tabsRegs _).bind fun i => (Grows.loop fun ps => ?_).bind fun s =>
    (Grows.foldThree _ _ _ _).bind fun t => Grows.pure _
  unfold foldRound
  refine (Grows.foldThree _ _ _ _).bind fun t => ?_
  obtain ⟨R, Q, O⟩ := t
  exact (Grows.lit _).bind fun z => (Grows.call1 _ _).bind fun e => (Grows.ite (Grows.pure _) (hGe _ _ _)).bind
    fun nx => Grows.pure _

theorem Typed.foldRoundsB {peelB : TabB → Bld (TabB × TabB)} {stepB : TabB → TabB → Bld TabB} {m : Nat}
    (hTe : ∀ m R Q O, AllGe m R.regs → AllGe m Q.regs → AllGe m O.regs →
      Typed m (fun r : Array Nat => ∀ a ∈ r, m ≤ a) (foldElse peelB stepB R Q O)) (k : Nat) {rest P out : TabB}
    (hR : AllGe m rest.regs) (hP : AllGe m P.regs) (ho : AllGe m out.regs) :
    Typed m (fun _ => True) (foldRoundsB peelB stepB k rest P out) := by
  rw [foldRoundsB_eq]
  have hA : tabsRegs [rest, P, out] = Pure.pure (rest.regs ++ P.regs ++ out.regs) := by rw [tabsRegs_eq]; simp
  rw [hA, pure_bind]
  have hI : ∀ a ∈ (rest.regs ++ P.regs ++ out.regs).toArray, m ≤ a := fun a ha => by
    simp only [List.mem_toArray, List.mem_append] at ha; rcases ha with (ha | ha) | ha <;> first | exact hR a ha | exact hP a ha | exact ho a ha
  refine (Typed.loop (k := k) hI fun n' hn' => ?_).bind fun s hs => ?_
  · have hl : (List.range' n' (rest.regs ++ P.regs ++ out.regs).toArray.size).length =
        rest.regs.length + P.regs.length + out.regs.length := by simp; omega
    obtain ⟨R, Q, O, h3, gR, gQ, gO⟩ := foldThree_ge (m := m) (ps := (List.range' n' (rest.regs ++ P.regs ++ out.regs).toArray.size)) hl
      (fun a ha => by rw [List.mem_range'_1] at ha; omega)
    unfold foldRound
    simp only [List.toList_toArray, h3, pure_bind]
    refine (Typed.lit _).bind fun z hz => (Typed.call1 (fun a ha => ?_)).bind fun e he => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Array.mem_def, List.toList_toArray] at ha
      rcases ha with rfl | rfl
      · exact gQ _ (by simp [TabB.regs])
      · exact hz
    · refine (Typed.ite he (Typed.pure ?_) (hTe m R Q O gR gQ gO)).bind fun nx hnx => Typed.pure ⟨hnx, he⟩
      intro a ha; rw [Array.mem_def, List.toList_toArray, List.mem_range'_1] at ha; omega
  · have hl : s.toList.length = rest.regs.length + P.regs.length + out.regs.length := by simpa [Nat.add_assoc] using hs.1
    obtain ⟨R, Q, O, h3, gR, gQ, gO⟩ := foldThree_ge (m := m) (ps := s.toList) hl (fun a ha => hs.2 a (by simpa using ha))
    rw [h3, pure_bind]
    exact Typed.pure trivial

/-- `foldB`'s body on the tables `I` (the arrays) and `ev`, `peel` and `step` the round's. -/
def foldBody (E V : Obj) (peel : TabB → Bld (TabB × TabB)) (step : TabB → TabB → Bld TabB) (Ia ev : TabB) :
    Bld TabB := do
  let (m, _, _, _) ← arrCol "fold" Ia.key
  let (T, x, y) ← crossB Ia.n ev.n Ia.key ev.val
  foldRoundsB peel step (← call1 (kernel% USize.add) #[m, ← lit (.size 2)]) (← coreflB Ia.n Ia.key)
    (← canonT ⟨T, x, y⟩) (← zeroB (.arr E) V)

theorem foldB_eq (E V : Obj) (left : Bool) (n : Nat) (X : Cols) (ev : TabB) (step : TabB → TabB → Bld TabB) :
    foldB E V left n X ev step = funT [⟨n, X, []⟩, ev] fun
      | [Ia, ev] => foldBody E V (peelB E left) step Ia ev
      | _ => throw "fold: not two tables" := rfl

theorem Grows.foldBody {E V : Obj} {peelB : TabB → Bld (TabB × TabB)} {step : TabB → TabB → Bld TabB}
    (hGe : ∀ R Q O, Grows I (foldElse peelB step R Q O)) (Ia ev : TabB) : Grows I (foldBody E V peelB step Ia ev) := by
  unfold Plan.foldBody
  refine (show Grows I (arrCol "fold" Ia.key) by unfold arrCol; split <;> first | exact Grows.pure _ | exact Grows.throw _).bind
    fun r => ?_
  obtain ⟨m, a, b, c⟩ := r
  refine (Grows.crossB _ _ _ _).bind fun t => ?_
  obtain ⟨T, x, y⟩ := t
  exact (Grows.lit _).bind fun l => (Grows.call1 _ _).bind fun a => (Grows.coreflB _ _).bind fun R =>
    (Grows.canonT _).bind fun Q => (Grows.zeroB _ _).bind fun O => Grows.foldRoundsB hGe _ _ _ _

theorem Typed.foldBody {E V : Obj} {peelB : TabB → Bld (TabB × TabB)} {step : TabB → TabB → Bld TabB} {m : Nat}
    (hTe : ∀ m R Q O, AllGe m R.regs → AllGe m Q.regs → AllGe m O.regs →
      Typed m (fun r : Array Nat => ∀ a ∈ r, m ≤ a) (foldElse peelB step R Q O)) {Ia ev : TabB}
    (hI : AllGe m Ia.regs) (hev : AllGe m ev.regs) : Typed m (fun _ => True) (foldBody E V peelB step Ia ev) := by
  have hIn : m ≤ Ia.n := hI _ (by simp [TabB.regs])
  have hIk : AllGe m (Cols.regs Ia.key) := fun a ha => hI a (by simp [TabB.regs, Cols.regs_append, ha])
  have hen : m ≤ ev.n := hev _ (by simp [TabB.regs])
  have hev' : AllGe m (Cols.regs ev.val) := fun a ha => hev a (by simp [TabB.regs, Cols.regs_append, ha])
  unfold Plan.foldBody
  refine (show Typed m (fun r : Nat × Nat × Nat × Cols => m ≤ r.1) (arrCol "fold" Ia.key) by
    unfold arrCol; split
    · rename_i _ p mm lo hi f heq
      exact Typed.pure (hIk _ (by rw [heq]; simp [Cols.regs, Col.regs]))
    · exact Typed.throw _).bind fun r hr => ?_
  obtain ⟨mm, a, b, c⟩ := r
  refine (Typed.crossB hIn hen hIk hev').bind fun t ht => ?_
  obtain ⟨T, x, y⟩ := t
  refine (Typed.lit _).bind fun l hl => (Typed.call1 (fun a ha => ?_)).bind fun s hs =>
    (Typed.coreflB (m := m) _ hIn hIk).bind fun R hR => (Typed.canonT (m := m) ⟨T, x, y⟩ ?_).bind fun Q hQ =>
    (Typed.zeroB (m := m) _ _).bind fun O hO => Typed.foldRoundsB hTe _ hR hQ hO
  · simp only [Array.mem_def, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hr
    · exact hl
  · intro a ha
    simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · exact ht.1
    · exact ht.2.1 a ha
    · exact ht.2.2 a ha
-- lamB

/-- **`funV` of one parameter table `⟨n, cs, []⟩` and one more table `R`** (`funV_builds`, `Us = [R']`): the registers
    `cs`, `R.regs` hold `xv`, `rv`, `n` the count `nv`; the body `b` on the registers after them (`R'` of `R`'s shape)
    answers a table `U` with `P U` whose registers hold `o`; `kk` continues with a table with `P` holding `o`.
    `funV1_builds` with a second table. -/
theorem funVR_builds {fg : Array Fun × Array Fun} {rs : Array Val} {n : Nat} {cs : Cols} {R : TabB} {xv rv : List Val}
    {nv : USize} {P : TabB → Prop} {b : Nat → Cols → List TabB → Bld TabB} {kk : TabB → Bld (Array Nat)}
    {o out : Array Val}
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some xv) (hn : rs[n]? = some (.size nv))
    (hR : R.regs.mapM (fun i => rs[i]?) = some rv) (hfo : Ordered fg.1)
    (hb : ∀ n X Ts, Grows I (b n X Ts)) (hlen : ∀ U, P U → U.regs.length = o.size)
    (hPs : ∀ U V : TabB, Cols.shape V.key = Cols.shape U.key → Cols.shape V.val = Cols.shape U.val → P U → P V)
    (hT : ∀ (cs' : Cols) (R' : TabB), Cols.shape cs' = Cols.shape cs → Cols.shape R'.key = Cols.shape R.key →
      Cols.shape R'.val = Cols.shape R.val → Cols.regs cs' = List.range' (rs.size + 1) (Cols.regs cs).length →
      R'.regs = List.range' (rs.size + 1 + (Cols.regs cs).length) R.regs.length →
      Typed rs.size (fun _ => True) (b rs.size cs' [R']))
    (hB : ∀ (cs' : Cols) (R' : TabB), Cols.shape cs' = Cols.shape cs → Cols.shape R'.key = Cols.shape R.key →
      Cols.shape R'.val = Cols.shape R.val → Cols.regs cs' = List.range' (rs.size + 1) (Cols.regs cs).length →
      R'.regs = List.range' (rs.size + 1 + (Cols.regs cs).length) R.regs.length →
      ∃ fg1, Builds abiOf I fg fg1 (b rs.size cs' [R'] >>= answerRegs P) (rs ++ ((Val.size nv :: xv) ++ rv).toArray) o)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (V : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → P V → V.regs.mapM (fun i => (rs ++ ys)[i]?) = some o.toList →
      ∃ fg', Builds abiOf I fg2 fg' (kk V) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (funV n cs [R] b >>= kk) rs out := by
  have hA0 : tabsRegs [(⟨n, cs, []⟩ : TabB)] = Pure.pure (n :: Cols.regs cs) := by
    rw [tabsRegs_eq]; simp [TabB.regs]
  have hA : tabsRegs [(⟨n, cs, []⟩ : TabB), R] = Pure.pure ((n :: Cols.regs cs) ++ R.regs) := by
    rw [tabsRegs_eq]; simp [TabB.regs]
  obtain ⟨A', Y, t1, -, -, t4⟩ := tab_spec (⟨n, cs, []⟩ : TabB)
  obtain rfl := pure_inj (t1.symm.trans hA0)
  obtain ⟨V0', v1, v2, -, v4, v5⟩ := t4 (List.range' rs.size (n :: Cols.regs cs).length)
    (List.range' (rs.size + (n :: Cols.regs cs).length) R.regs.length) (by simp)
  obtain ⟨V2, w1, w3, w4, w5⟩ := tabsAt_rest R (List.range' (rs.size + (n :: Cols.regs cs).length) R.regs.length) []
    (by simp)
  rw [List.append_nil] at w1
  have hrng : List.range' rs.size (((n :: Cols.regs cs) ++ R.regs).length) =
      List.range' rs.size (n :: Cols.regs cs).length ++
        List.range' (rs.size + (n :: Cols.regs cs).length) R.regs.length := by
    rw [List.length_append, ← List.range'_append_1]
  have hUs : tabsAt ((⟨n, cs, []⟩ : TabB) :: [R]) (List.range' rs.size ((n :: Cols.regs cs) ++ R.regs).length) =
      Pure.pure (V0' :: [V2], []) := by
    rw [show ((⟨n, cs, []⟩ : TabB) :: [R]) = [⟨n, cs, []⟩] ++ [R] from rfl, tabsAt_append, hrng, v1, pure_bind]
    dsimp only; rw [w1, pure_bind]
    rfl
  obtain ⟨n0, cs', val⟩ := V0'
  dsimp only at v4 v5
  obtain rfl : val = [] := by rw [Cols.shape_eq_map, Cols.shape_eq_map] at v5; simpa using v5
  rw [tabsRegs_eq] at v2
  have v2' := pure_inj v2
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TabB.regs, List.length_cons, List.range'_succ,
    List.cons.injEq] at v2'
  obtain ⟨rfl, hr'⟩ := v2'
  have hw : rs.size + (Cols.regs cs).length + 1 = rs.size + 1 + (Cols.regs cs).length := by omega
  have hr2 : V2.regs = List.range' (rs.size + 1 + (Cols.regs cs).length) R.regs.length := by
    rw [w5, List.length_cons, show rs.size + ((Cols.regs cs).length + 1) = rs.size + 1 + (Cols.regs cs).length by omega]
  obtain ⟨fg1, ⟨a1, ha1⟩, hb1, hB1⟩ := hB cs' V2 v4 w3 w4 hr' hr2
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := ((n :: Cols.regs cs) ++ R.regs).length) (rs := rs)
    (hT cs' V2 v4 w3 w4 hr' hr2)
  refine funV_builds (P := P) (fg1 := fg1) (Us := [V2]) (T := ⟨rs.size, cs', []⟩)
    (pv := ((Val.size nv :: xv) ++ rv).toArray) (o := o) (ctys := ctys) hA
    (fun _ => reads_of (by rw [List.mapM_append, List.mapM_cons, hn, hx, hR]; rfl)) hUs (hB1 #[]) hfo hb
    (fun U body xs R rtys h _ hR hy is => hcl U body _ R rtys h hR hy is) ?_
  intro U hP fg2 R' V ys he hf ho' hR hV
  obtain ⟨AU, YU, u1, -, -, u4⟩ := tab_spec U
  rw [tabsRegs_eq] at u1
  obtain rfl := (pure_inj u1).symm
  have hl : R'.toList.length = (U.regs).length := by
    have h1 := mapM_ok_size (hR "")
    rw [hlen U hP]
    simpa using h1.symm
  obtain ⟨V', f1, f2, -, f4, f5⟩ := u4 R'.toList [] (by simpa using hl)
  rw [List.append_nil] at f1
  obtain rfl : V = V' := by
    have := pure_inj (hV.symm.trans f1); simp only [Prod.mk.injEq, List.cons.injEq, and_true] at this; exact this
  rw [tabsRegs_eq] at f2
  have f2' := pure_inj f2
  have hread := holds_of_reg (hR "")
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at f2'
  rw [← f2'] at hread
  obtain ⟨e2, he2⟩ := he
  exact hkk fg2 V ys ⟨a1 ++ e2, by rw [he2, ha1, Array.append_assoc]⟩ (hb1.trans (GExt.funs ⟨e2, he2⟩ hf)) ho'
    (hPs U V f4 f5 hP) hread

-- lamOf steps

/-- **`lamOf`**, the chain in the order the model computes it, as the premises of `lamA_builds` (`hcat`
    to `hsca`), the payload `ite` (`pn`, `Pv`: `r.val` itself at `r.n = 0`, else `y` gathered at `ix`), `lamLoHi_builds`
    (`hlo0`, `hlo` clamped by `mc`, `hw`, `hsc`, `hhi0`, `hhi`), `lamMask_builds` (`he`, `hwh`) and `lamTail_builds`
    (`hg1 hg2 hgD hglo hghi hc`) state them: `bs` the group columns of `D` then `r.key`, `cm` the `.gt n` mask of the
    positions, `cD` the `D` row count per group (`K` groups), `lo`, `hi` the cell bounds, `e` the group mask, `sel` the
    kept groups, `t1`, `iD` their first rows. -/
theorem _root_.Rel.Tab.lamOf_steps {A B : Obj} {n : USize} {D : Vals A n} {r : Tab A B} {T : Tab A (.arr B)}
    (h : Tab.lamOf D r = .ok T) :
    ∃ (N : USize) (Z : Vals A N) (bs : List (AscKey × Enc)) (bv : List Enc) (bp : Enc) (kc : Nat) (bg bf cm cD w1 h1 e sel t1 iD : Enc)
      (pn : USize) (Pv : Vals B pn) (mc lo0 lo hi0 hi : Arr .i64 kc.toUSize) (M : USize) (gD : Vals A M)
      (lo' hi' : Arr .i64 M),
      catRows n r.n = .ok N ∧ N.toNat < 2 ^ 63 ∧ ValsB.concat N D r.key = .ok Z ∧ ValsB.cols Z = .ok bs ∧
      kasc N bs = .ok (bv, bp) ∧ kseen N ((bs.map (·.1)).zip bv) = .ok (kc, bg, bf) ∧
      colMap .first N bp bp .i64 .i64 [] [(.gt, n.toUInt64)] = .ok cm ∧
      kscatter .add N bg cm kc.toUSize 0 = .ok cD ∧
      (r.n = 0 → pn = r.n ∧ HEq Pv r.val) ∧
      (r.n ≠ 0 → pn = N ∧ ∃ (ix : Enc) (y : Vals B N),
        colMap .first N bp bp .i64 .i64 [] [(.add, 0 - n.toUInt64), (.max, 0)] = .ok ix ∧
        ValsB.gather N ix r.val = .ok y ∧ HEq Pv y) ∧
      constArr kc.toUSize pn.toUInt64 = .ok mc ∧ colArr .add kc.toUSize bf cD = .ok lo0 ∧
      colArr .min kc.toUSize lo0.enc mc.enc (hF := Or.inr (nulFree₂ lo0.plain mc.plain)) = .ok lo ∧
      colConst N 1 = .ok w1 ∧ kscatter .add N bg w1 kc.toUSize 0 = .ok h1 ∧ colArr .add kc.toUSize bf h1 = .ok hi0 ∧
      colArr .min kc.toUSize hi0.enc mc.enc (hF := Or.inr (nulFree₂ hi0.plain mc.plain)) = .ok hi ∧
      colMap .first kc.toUSize cD cD .i64 .i64 [] [(.lt, 0)] = .ok e ∧ whereCol kc.toUSize e = .ok (M, sel) ∧
      kgather M sel kc.toUSize bf = .ok t1 ∧ kgather M t1 N bp = .ok iD ∧
      ValsB.gather M iD D = .ok gD ∧ Arr.gather M sel lo = .ok lo' ∧ Arr.gather M sel hi = .ok hi' ∧
      Tab.canon (⟨M, gD, ⟨pn, lo', hi', Pv⟩⟩ : Tab A (.arr B)) = .ok T := by
  unfold Tab.lamOf at h
  obtain ⟨N, hcat, h⟩ := except_bind_ok h
  dsimp only at h
  by_cases hge : 2 ^ 63 ≤ N.toNat
  · rw [if_pos hge] at h; cases h
  rw [if_neg hge] at h
  obtain ⟨-, -, h⟩ := except_bind_ok h
  obtain ⟨Z, hconc, h⟩ := except_bind_ok h
  obtain ⟨es, hes, h⟩ := except_bind_ok h
  obtain ⟨⟨vs, p⟩, hka, h⟩ := except_bind_ok h
  obtain ⟨⟨k, g, f⟩, hks, h⟩ := except_bind_ok h
  obtain ⟨cm, hcm, h⟩ := except_bind_ok h
  obtain ⟨cD, hsca, h⟩ := except_bind_ok h
  obtain ⟨⟨pn, Pv⟩, hpay, h⟩ := except_bind_ok h
  dsimp only at h
  have hZ : r.n = 0 → pn = r.n ∧ HEq Pv r.val := fun h0 => by
    rw [if_pos h0] at hpay; cases hpay; exact ⟨rfl, HEq.rfl⟩
  have hP : r.n ≠ 0 → pn = N ∧ ∃ (ix : Enc) (y : Vals B N),
      colMap .first N p p .i64 .i64 [] [(.add, 0 - n.toUInt64), (.max, 0)] = .ok ix ∧
      ValsB.gather N ix r.val = .ok y ∧ HEq Pv y := fun h0 => by
    rw [if_neg h0] at hpay
    obtain ⟨ix, hix, hpay⟩ := except_bind_ok hpay
    obtain ⟨y, hy, hpay⟩ := except_bind_ok hpay
    cases hpay; exact ⟨rfl, ix, y, hix, hy, HEq.rfl⟩
  obtain ⟨mc, hmc, h⟩ := except_bind_ok h
  obtain ⟨lo0, hlo0, h⟩ := except_bind_ok h
  obtain ⟨lo, hlo, h⟩ := except_bind_ok h
  obtain ⟨w1, hw, h⟩ := except_bind_ok h
  obtain ⟨h1, hsc, h⟩ := except_bind_ok h
  obtain ⟨hi0, hhi0, h⟩ := except_bind_ok h
  obtain ⟨hi, hhi, h⟩ := except_bind_ok h
  obtain ⟨e, he, h⟩ := except_bind_ok h
  obtain ⟨⟨M, sel⟩, hwh, h⟩ := except_bind_ok h
  obtain ⟨t1, hg1, h⟩ := except_bind_ok h
  obtain ⟨iD, hg2, h⟩ := except_bind_ok h
  obtain ⟨gD, hgD, h⟩ := except_bind_ok h
  obtain ⟨lo', hglo, h⟩ := except_bind_ok h
  obtain ⟨hi', hghi, h⟩ := except_bind_ok h
  exact ⟨N, Z, es, vs, p, k, g, f, cm, cD, w1, h1, e, sel, t1, iD, pn, Pv, mc, lo0, lo, hi0, hi, M, gD, lo', hi', hcat,
    Nat.lt_of_not_le hge, hconc, hes, hka, hks, hcm, hsca, hZ, hP, hmc, hlo0, hlo, hw, hsc, hhi0, hhi, he, hwh, hg1,
    hg2, hgD, hglo, hghi, h⟩

/-- **`lamB`, stage A** (`catB` to `cD`): the rows of `X` (`n1`) then `Y` (`n2`) are `Z` (`N` rows below `2^63`: the guard),
    their groups over `Z` (`ascSeenB_builds` of `concatB_builds`), `nc` the constant column of `n1`, and per group the
    count `cD` of `X`'s rows (`.lt` of the positions against `nc` is the model's `.gt n1` post-op, `colMap_const_eq`;
    `scatterB_builds`). `kk` continues with the registers of `N`, the group count, `g`, `f`, `p`, `nc`, `cD`. -/
theorem lamA_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {B : Obj} {n1 n2 N : USize}
    {X : Vals B n1} {Y : Vals B n2} {Z : Vals B N} {cx cy : Cols} {a1 a2 : Nat} {fg : Array Fun × Array Fun}
    {rs out : Array Val} {bs : List (AscKey × Enc)} {bv : List Enc} {bp bg bf z cm cD nc : Enc} {kc : Nat}
    {rr : Enc × Option UInt64} {kk : Nat × Nat → Nat × Nat × Nat × Nat → Nat → Nat → Bld (Array Nat)}
    (hcx : ColsOf B cx) (hcy : ColsOf B cy) (hn1 : rs[a1]? = some (.size n1)) (hn2 : rs[a2]? = some (.size n2))
    (hx : (Cols.regs cx).mapM (fun i => rs[i]?) = some X.regVals)
    (hy : (Cols.regs cy).mapM (fun i => rs[i]?) = some Y.regVals)
    (hcat : catRows n1 n2 = .ok N) (hlt : N.toNat < 2 ^ 63) (hconc : ValsB.concat N X Y = .ok Z)
    (hbs : ValsB.cols Z = .ok bs) (hka : kasc N bs = .ok (bv, bp))
    (hks : kseen N ((bs.map (·.1)).zip bv) = .ok (kc, bg, bf))
    (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 0 = .ok z)
    (hsc : kscan .max false .i64 .i64 N (some z) [(N, z), (N, bg)] [] [] = .ok rr)
    (hkc : colConst N n1.toUInt64 = .ok nc) (hkn : ∃ o, colMap .lt N bp nc = .ok o)
    (hcm : colMap .first N bp bp .i64 .i64 [] [(.gt, n1.toUInt64)] = .ok cm)
    (hsca : kscatter .add N bg cm kc.toUSize 0 = .ok cD) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (r : Nat × Nat) (q : Nat × Nat × Nat × Nat) (c d : Nat),
      (∃ y, fg2.1 = fg.1 ++ y) → GExt I fg fg2 → Ordered fg2.1 → Extends rs R →
      [r.1, q.1, q.2.1, q.2.2.1, q.2.2.2, c, d].mapM (fun i => R[i]?) =
        some [.size N, .size kc.toUSize, Reg.put bg, Reg.put bf, Reg.put bp, Reg.put nc, Reg.put cD] →
      ∃ fg', Builds abiOf I fg2 fg' (kk r q c d) R out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let r ← catB a1 a2
      guard (← call1 (kernel% USize.decLt) #[r.1, ← lit (.size (2 ^ 63))]) "lam: rows past 2^63" #[r.1]
      let q ← ascSeenB r.1 (← concatB r.1 a1 a2 r.2 cx cy)
      let nc ← constB r.1 (← u64B a1)
      let cD ← scatterB .add r.1 q.2.1 (← mapB .lt r.1 q.2.2.2 nc) q.1
      kk r q nc cD) rs out := by
  have hNs : N.toNat = n1.toNat + n2.toNat := catRows_ok hcat
  have hnm : n1.toNat + n2.toNat < 2 ^ 63 := hNs ▸ hlt
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  obtain ⟨zc, oc, f', hzc, hoc⟩ := hc n1 n2 hnm
  obtain ⟨o, ho⟩ := hkn
  obtain ⟨f1, ho'⟩ := colMap_kscan ho
  obtain rfl : o = cm := colMap_const_eq hkc ho hcm (fun w v h => by simpa [Op.eval] using h)
  refine Builds.bind2F (Free.catB _ _) (catB_builds hn1 hn2 hcat hzc hoc) fun r1 r2 R2 hr1 hr2 hE => ?_
  dsimp only
  refine litE fun c1 R5 h1 m5 => ?_
  up m5 [hr1 hr2]
  have hE5 : Extends rs R5 := fun h => m5 (hE h)
  refine call1E (v := .bit (decide (N < 2 ^ 63))) (by abiK) rfl
    (reads_of (l := [r1, c1]) (vs := [.size N, .size (2 ^ 63)]) (by simp [hr1, h1])) (by simp [arg, hsz, Out.out]; rfl)
    rfl fun g R6 hg m6 => ?_
  up m6 [hr1 hr2]
  have hE6 : Extends rs R6 := fun h => m6 (hE5 h)
  have hlt' : N < 2 ^ 63 := by rw [USize.lt_iff_toNat_lt, h63]; exact hlt
  refine Builds.guardE (by simpa [hlt'] using hg) ?_
  refine concatB_builds hc h63 B (x := X) (y := Y) (z := Z) hcx hcy (mapM_extends hE6 hx) (mapM_extends hE6 hy) hr1
    (hE6 hn1) (hE6 hn2) hconc hfo ?_
  intro fg2 cs' ys heC hfC hoC hs hr
  refine ascSeenB_builds B (x := Z) (cs := cs') (L := Cols.regs cs') (n := r1) (ColsOf.shape B hcx hs) (regsOf_eq _) hr
    (get_app hr1) hbs (Nat.le_of_lt hlt) hka hks hz hsc hoC ?_
  intro fg3 ys2 a b c d he3 hf3 ho3 hread3
  dsimp only
  obtain ⟨ha, hread3⟩ := mapM_get_cons hread3
  obtain ⟨hb, hread3⟩ := mapM_get_cons hread3
  obtain ⟨hc', hread3⟩ := mapM_get_cons hread3
  obtain ⟨hd, -⟩ := mapM_get_cons hread3
  have hn1x : (R6 ++ ys ++ ys2)[a1]? = some (.size n1) := get_app (get_app (hE6 hn1))
  have hr1x : (R6 ++ ys ++ ys2)[r1]? = some (.size N) := get_app (get_app hr1)
  refine Builds.bind1F (Free.call1 _ _) (u64B_builds hn1x) fun w R9 hw m9 => ?_
  up m9 [ha hb hc' hd hr1x hn1x]
  refine Builds.bind1F (Free.constB _ _) (constB_builds hr1x hw (by rw [← Rel.colConst_eq]; exact hkc)) fun cc R10 hcc m10 => ?_
  up m10 [ha hb hc' hd hr1x]
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hr1x hd (enc_get_put _) hcc (enc_get_put _) (by rop)
    (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) ho') fun mm R11 hmm m11 => ?_
  up m11 [ha hb hc' hd hr1x hcc]
  refine Builds.bind1F (Free.scatterB _ _ _ _ _ _) (scatterB_builds hr1x hb hmm ha (by rop) hsca) fun cd R12 hcd m12 => ?_
  up m12 [ha hb hc' hd hr1x hcc hmm]
  obtain ⟨e1', h1'⟩ := heC
  obtain ⟨e2', h2'⟩ := he3
  refine hkk fg3 R12 (r1, r2) (a, b, c, d) cc cd ⟨e1' ++ e2', by rw [h2', h1', Array.append_assoc]⟩ (hfC.trans (GExt.funs ⟨e2', h2'⟩ hf3)) ho3
    (fun h => m12 (m11 (m10 (m9 (get_app (get_app (hE6 h))))))) ?_
  simp only [List.mapM_cons, List.mapM_nil, hr1x, ha, hb, hc', hd, hcc, hcd]
  rfl

/-- `lamB`'s payload registers where `r` has rows (`ite`'s else branch): the count `N` and `r.val`'s columns `cv`
    gathered at the index `max(p - nc, 0)` (the model's `[(.add, 0 - n), (.max, 0)]` post-ops). -/
def lamIx (N p nc rn : Nat) (cv : Cols) : Bld (Array Nat) := do
  let ix ← mapB .max N (← mapB .sub N p nc) (← wordsB N 0)
  pure (#[N] ++ (← regsOf (← gatherCols N ix rn cv)).toArray)

theorem Grows.lamIx (N p nc rn : Nat) (cv : Cols) : Grows I (lamIx N p nc rn cv) := by
  unfold Plan.lamIx
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun s1 => (Grows.wordsB _ _).bind fun w0 =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun ix => (Grows.gatherCols _ _ _ _).bind fun gc => ?_
  rw [regsOf_eq, pure_bind]; exact Grows.pure _

theorem Runs.lamIx (N p nc rn : Nat) (cv : Cols) :
    Runs I (fun r => r.size = (Cols.regs cv).length + 1) (lamIx N p nc rn cv) := by
  unfold Plan.lamIx
  refine (Runs.mapB _ _ _ _ _ _ _ _).bind fun s1 _ => (Runs.wordsB _ _).bind fun w0 _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun ix _ => (Runs.gatherCols _ _ _ _).bind fun gc hgc => ?_
  rw [regsOf_eq, pure_bind]
  have : (Cols.regs gc).length = (Cols.regs cv).length := by rw [← Cols.regs_shape gc, hgc]; exact Cols.regs_shape cv
  exact Runs.pure (by simp [this])

/-- **`lamB`'s payload `ite`, `r` empty** (`rn = 0`): the true branch answers `r.n` and `r.val`'s registers (`Yv`), the
    else branch is only run (`Runs.lamIx`); `m` the constant column of the payload count `rn`. -/
theorem lamPayZ_builds {B : Obj} {rn kv : USize} {Yv : ValsB false B rn} {mc : Enc} {cv : Cols}
    {rnr k N p nc : Nat} {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : Array Nat → Nat → Bld (Array Nat)}
    (hcv : ColsOf B cv) (hrn : rs[rnr]? = some (.size rn)) (h0 : rn = 0)
    (hv : (Cols.regs cv).mapM (fun i => rs[i]?) = some Yv.regVals) (hk : rs[k]? = some (.size kv))
    (hmc : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) kv rn.toUInt64 = .ok mc) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (pay : Array Nat) (m : Nat), (∃ y, fg2.1 = fg.1 ++ y) →
      GExt I fg fg2 → Ordered fg2.1 → Extends rs R → pay.toList.mapM (fun i => R[i]?) = some (.size rn :: Yv.regVals) →
      R[m]? = some (Reg.put mc) → ∃ fg', Builds abiOf I fg2 fg' (kk pay m) R out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let z ← lit (.size 0)
      let e ← call1 (kernel% USize.decEq) #[rnr, z]
      let pay ← ite e (do pure (#[rnr] ++ (← regsOf cv).toArray)) (lamIx N p nc rnr cv)
      let m ← constB k (← u64B (← nth pay 0 "if"))
      kk pay m) rs out := by
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  refine litE fun c1 R5 h1 m5 => ?_
  up m5 [hrn hk]
  replace hv := mapM_extends m5 hv
  refine call1E (v := .bit (decide (rn = 0))) (by abiK) rfl
    (reads_of (l := [rnr, c1]) (vs := [.size rn, .size 0]) (by simp [hrn, h1])) (by simp [arg, hsz, Out.out]; rfl)
    rfl fun e R6 he m6 => ?_
  up m6 [hrn hk]
  replace hv := mapM_extends m6 hv
  have hbit : R6[e]? = some (.bit true) := by rw [he]; simp [h0]
  obtain ⟨re, je, n', fg2, hrun, hsz', hog, hext, hg⟩ :=
    Runs.runG (I := I) (Runs.lamIx N p nc rnr cv) (Grows.lamIx N p nc rnr cv) R6.size fg hfo
  have hl : (rnr :: Cols.regs cv).mapM (fun i => R6[i]?) = some (.size rn :: Yv.regVals) := by
    rw [List.mapM_cons, hrn, hv]; rfl
  have htB : Builds abiOf I fg fg (do pure (#[rnr] ++ (← regsOf cv).toArray) : Bld (Array Nat)) R6
      (Val.size rn :: Yv.regVals).toArray := by
    rw [regsOf_eq, pure_bind]
    exact Builds.pure fun who => by simpa using reads_of (who := who) hl
  refine Builds.bindF (Free.ite _ _ _) (Builds.ite_true hbit htB hrun
    (by simp [hsz', ColsOf.regs_length hcv Yv]) ⟨hext, hg⟩) fun pay ys hpay => ?_
  have hpr := holds_of_reg (hpay "")
  cases hpl : pay.toList with
  | nil => rw [hpl] at hpr; simp at hpr
  | cons a0 as =>
    rw [hpl] at hpr
    obtain ⟨ha0, hras⟩ := mapM_get_cons hpr
    rw [nth_of (show pay[0]? = some a0 by rw [← Array.getElem?_toList, hpl]; rfl), pure_bind]
    refine Builds.bind1F (Free.call1 _ _) (u64B_builds ha0) fun w R9 hw m9 => ?_
    refine Builds.bind1F (Free.constB _ _) (constB_builds (m9 (get_app hk)) hw hmc) fun mm R10 hmm m10 => ?_
    obtain ⟨e1, h1'⟩ := hext
    refine hkk fg2 R10 pay mm ⟨e1, h1'⟩ hg hog (fun h => m10 (m9 (get_app (m6 (m5 h))))) ?_ hmm
    have hx : Extends (R6 ++ ys) R10 := fun h => m10 (m9 h)
    rw [hpl]
    exact mapM_extends hx (by rw [List.mapM_cons]; simp [ha0, hras])

/-- **`lamB`'s payload `ite`, `r` non-empty** (`rn ≠ 0`): the else branch answers `N` and `r.val` (`Yv`) gathered at the
    index column `ix`; the true branch is only run. The index is a kernel formulation difference, so it comes as the
    plan's own kernel chain on the concrete values: `p - nc` (`hsub`), the `0` words (`hw0`), their `max` (`hmx`), and
    the model's `ValsB.gather` at that `ix` (`hy`; the model's post-op `colMap` result equals `ix`, `lamPay` premise
    `hix` of the caller). `m` the constant column of `N`. -/
theorem lamPayP_builds {B : Obj} {rn N kv : USize} {Yv : ValsB false B rn} {y : ValsB false B N} {mc pe nce s1 w0 ix : Enc}
    {f1 f2 : Option UInt64} {cv : Cols} {rnr k Nr p nc : Nat} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : Array Nat → Nat → Bld (Array Nat)}
    (hcv : ColsOf B cv) (hrn : rs[rnr]? = some (.size rn)) (h0 : rn ≠ 0)
    (hv : (Cols.regs cv).mapM (fun i => rs[i]?) = some Yv.regVals) (hk : rs[k]? = some (.size kv))
    (hN : rs[Nr]? = some (.size N)) (hp : rs[p]? = some (Reg.put pe)) (hnc : rs[nc]? = some (Reg.put nce))
    (hsub : kscan .sub false .i64 .i64 N none [(N, pe), (N, nce)] [] [] = .ok (s1, f1))
    (hw0 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 0 = .ok w0)
    (hmx : kscan .max false .i64 .i64 N none [(N, s1), (N, w0)] [] [] = .ok (ix, f2))
    (hy : ValsB.gather N ix Yv = .ok y)
    (hmc : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) kv N.toUInt64 = .ok mc) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (pay : Array Nat) (m : Nat), (∃ y, fg2.1 = fg.1 ++ y) →
      GExt I fg fg2 → Ordered fg2.1 → Extends rs R → pay.toList.mapM (fun i => R[i]?) = some (.size N :: y.regVals) →
      R[m]? = some (Reg.put mc) → ∃ fg', Builds abiOf I fg2 fg' (kk pay m) R out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let z ← lit (.size 0)
      let e ← call1 (kernel% USize.decEq) #[rnr, z]
      let pay ← ite e (do pure (#[rnr] ++ (← regsOf cv).toArray)) (lamIx Nr p nc rnr cv)
      let m ← constB k (← u64B (← nth pay 0 "if"))
      kk pay m) rs out := by
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  refine litE fun c1 R5 h1 m5 => ?_
  up m5 [hrn hk hN hp hnc]
  replace hv := mapM_extends m5 hv
  refine call1E (v := .bit (decide (rn = 0))) (by abiK) rfl
    (reads_of (l := [rnr, c1]) (vs := [.size rn, .size 0]) (by simp [hrn, h1])) (by simp [arg, hsz, Out.out]; rfl)
    rfl fun e R6 he m6 => ?_
  up m6 [hrn hk hN hp hnc]
  replace hv := mapM_extends m6 hv
  have hbit : R6[e]? = some (.bit false) := by rw [he]; simp [h0]
  have htR : (do pure (#[rnr] ++ (← regsOf cv).toArray) : Bld (Array Nat)).run
        (#[], R6.size, fg.1, fg.2, fun _ => Pure.pure none) =
      .ok (#[rnr] ++ (Cols.regs cv).toArray, #[], R6.size, fg.1, fg.2, fun _ => Pure.pure none) := by
    rw [regsOf_eq, pure_bind]; simp [StateT.run_pure]; rfl
  obtain ⟨fg2, hE⟩ : ∃ fg2, Builds abiOf I fg fg2 (lamIx Nr p nc rnr cv) R6 (Val.size N :: y.regVals).toArray := by
    unfold Plan.lamIx
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hN hp (enc_get_put _) hnc (enc_get_put _) (by rop)
      (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hsub) fun sr R7 hsr m7 => ?_
    up m7 [hrn hk hN hp hnc]
    replace hv := mapM_extends m7 hv
    refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds hN hw0) fun wr R8 hwr m8 => ?_
    up m8 [hrn hk hN hp hnc hsr]
    replace hv := mapM_extends m8 hv
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hN hsr (enc_get_put _) hwr (enc_get_put _) (by rop)
      (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hmx) fun ir R9 hir m9 => ?_
    up m9 [hrn hk hN hp hnc]
    replace hv := mapM_extends m9 hv
    refine gatherCols_builds B hcv hv hN hir hrn hy hfo ?_
    intro fg3 cs' ys3 he3 hf3 ho3 hsh hreg
    rw [regsOf_eq, pure_bind]
    refine ⟨fg3, Builds.pure fun who => ?_⟩
    have hl : (Nr :: Cols.regs cs').mapM (fun i => (R9 ++ ys3)[i]?) = some (.size N :: y.regVals) := by
      rw [List.mapM_cons, get_app hN, hreg]; rfl
    simpa using reads_of (who := who) hl
  have hs : (#[rnr] ++ (Cols.regs cv).toArray).size = (Val.size N :: y.regVals).toArray.size := by
    simp [ColsOf.regs_length hcv y]
  obtain ⟨hext, hg⟩ : (∃ a, fg.1 = fg.1 ++ a) ∧ GExt I fg fg := ⟨⟨#[], by simp⟩, GExt.refl _⟩
  refine Builds.bindF (Free.ite _ _ _) (Builds.ite_false hbit htR hE hs ⟨hext, hg⟩) fun pay ys hpay => ?_
  have hof := Builds.ordered hE (Grows.lamIx Nr p nc rnr cv) hfo
  obtain ⟨⟨a1, ha1⟩, hb1, -⟩ := hE
  have hpr := holds_of_reg (hpay "")
  cases hpl : pay.toList with
  | nil => rw [hpl] at hpr; simp at hpr
  | cons a0 as =>
    rw [hpl] at hpr
    obtain ⟨ha0, hras⟩ := mapM_get_cons hpr
    rw [nth_of (show pay[0]? = some a0 by rw [← Array.getElem?_toList, hpl]; rfl), pure_bind]
    refine Builds.bind1F (Free.call1 _ _) (u64B_builds ha0) fun w R9 hw m9 => ?_
    refine Builds.bind1F (Free.constB _ _) (constB_builds (m9 (get_app hk)) hw hmc) fun mm R10 hmm m10 => ?_
    refine hkk fg2 R10 pay mm ⟨a1, ha1⟩ hb1 hof (fun h => m10 (m9 (get_app (m6 (m5 h))))) ?_ hmm
    have hx : Extends (R6 ++ ys) R10 := fun h => m10 (m9 h)
    rw [hpl]
    exact mapM_extends hx (by rw [List.mapM_cons]; simp [ha0, hras])

/-- **`lamB`'s payload `ite`, either branch**: `lamPayZ_builds` at `rn = 0` (the payload is `r.val`, `pn = rn`),
    `lamPayP_builds` otherwise (`pn = N`, `Pv` the gathered rows `y`); the caller states the branch as implications. -/
theorem lamPay_builds {B : Obj} {rn N kv pn : USize} {Yv : ValsB false B rn} {Pv : ValsB false B pn}
    {mc pe nce s1 w0 ix : Enc} {f1 f2 : Option UInt64} {cv : Cols} {rnr k Nr p nc : Nat}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : Array Nat → Nat → Bld (Array Nat)}
    (hcv : ColsOf B cv) (hrn : rs[rnr]? = some (.size rn))
    (hv : (Cols.regs cv).mapM (fun i => rs[i]?) = some Yv.regVals) (hk : rs[k]? = some (.size kv))
    (hN : rs[Nr]? = some (.size N)) (hp : rs[p]? = some (Reg.put pe)) (hnc : rs[nc]? = some (Reg.put nce))
    (hpnZ : rn = 0 → pn = rn) (hPvZ : rn = 0 → HEq Pv Yv) (hpnP : rn ≠ 0 → pn = N)
    (hPvP : rn ≠ 0 → ∃ y : ValsB false B N, HEq Pv y ∧ ValsB.gather N ix Yv = .ok y)
    (hsub : rn ≠ 0 → kscan .sub false .i64 .i64 N none [(N, pe), (N, nce)] [] [] = .ok (s1, f1))
    (hw0 : rn ≠ 0 → kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 0 = .ok w0)
    (hmx : rn ≠ 0 → kscan .max false .i64 .i64 N none [(N, s1), (N, w0)] [] [] = .ok (ix, f2))
    (hmc : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) kv pn.toUInt64 = .ok mc) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (pay : Array Nat) (m : Nat), (∃ y, fg2.1 = fg.1 ++ y) →
      GExt I fg fg2 → Ordered fg2.1 → Extends rs R →
      pay.toList.mapM (fun i => R[i]?) = some (.size pn :: Pv.regVals) →
      R[m]? = some (Reg.put mc) → ∃ fg', Builds abiOf I fg2 fg' (kk pay m) R out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let z ← lit (.size 0)
      let e ← call1 (kernel% USize.decEq) #[rnr, z]
      let pay ← ite e (do pure (#[rnr] ++ (← regsOf cv).toArray)) (lamIx Nr p nc rnr cv)
      let m ← constB k (← u64B (← nth pay 0 "if"))
      kk pay m) rs out := by
  by_cases h0 : rn = 0
  · obtain rfl := hpnZ h0
    obtain rfl := eq_of_heq (hPvZ h0)
    exact lamPayZ_builds (N := Nr) (p := p) (nc := nc) hcv hrn h0 hv hk hmc hfo hkk
  · obtain rfl := hpnP h0
    obtain ⟨y, hy, hgy⟩ := hPvP h0
    obtain rfl := eq_of_heq hy
    exact lamPayP_builds hcv hrn h0 hv hk hN hp hnc (hsub h0) (hw0 h0) (hmx h0) hgy hmc hfo hkk

/-- **`lamB`'s cell bounds** (`lo`, `hi` clamped to the payload count): `lo = f + cD` (the model's `colArr .add K f cD`,
    `hadd`), `hi = f + (the group sizes)`, the sizes the `scatterB .add` of the `1` words (`Rel.colConst_eq`: the model's
    `kscatter .add N g (colConst N 1) K 0`, `hsc`). The clamp `.min` against the payload-count column `mc` is the identity
    where the model's bounds are `≤` the payload count (`hmin`, `hmin2`: the premise at the concrete values, the model
    table's `Vals.WF`), so the registers hold `s1`, `s2` themselves. -/
theorem lamLoHi_builds {kv N : USize} {fe ce ge mc s1 s2 t1 t2 w1 h : Enc} {f1 f2 f3 f4 : Option UInt64}
    {f k Nr cD g m : Nat} {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : Nat → Nat → Bld (Array Nat)}
    (hk : rs[k]? = some (.size kv)) (hN : rs[Nr]? = some (.size N)) (hf : rs[f]? = some (Reg.put fe))
    (hc : rs[cD]? = some (Reg.put ce)) (hg : rs[g]? = some (Reg.put ge)) (hm : rs[m]? = some (Reg.put mc))
    (hadd : kscan .add false .i64 .i64 kv none [(kv, fe), (kv, ce)] [] [] = .ok (s1, f1))
    (hmin : kscan .min false .i64 .i64 kv none [(kv, s1), (kv, mc)] [] [] = .ok (t1, f2))
    (hw : colConst N 1 = .ok w1) (hsc : kscatter .add N ge w1 kv 0 = .ok h)
    (hadd2 : kscan .add false .i64 .i64 kv none [(kv, fe), (kv, h)] [] [] = .ok (s2, f3))
    (hmin2 : kscan .min false .i64 .i64 kv none [(kv, s2), (kv, mc)] [] [] = .ok (t2, f4)) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (a b : Nat), (∃ y, fg2.1 = fg.1 ++ y) →
      GExt I fg fg2 → Ordered fg2.1 → Extends rs R → [a, b].mapM (fun i => R[i]?) = some [Reg.put t1, Reg.put t2] →
      ∃ fg', Builds abiOf I fg2 fg' (kk a b) R out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let lo ← mapB .min k (← mapB .add k f cD) m
      let hi ← mapB .min k (← mapB .add k f (← scatterB .add Nr g (← wordsB Nr 1) k)) m
      kk lo hi) rs out := by
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hk hf (enc_get_put _) hc (enc_get_put _) (by rop)
    (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hadd) fun a R1 ha m1 => ?_
  up m1 [hk hN hf hc hg hm]
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hk ha (enc_get_put _) hm (enc_get_put _) (by rop)
    (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hmin) fun lo R2 hlo m2 => ?_
  up m2 [hk hN hf hc hg hm ha]
  refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds hN (by rw [← Rel.colConst_eq]; exact hw)) fun wr R3 hwr m3 => ?_
  up m3 [hk hN hf hc hg hm ha hlo]
  refine Builds.bind1F (Free.scatterB _ _ _ _ _ _) (scatterB_builds hN hg hwr hk (by rop) hsc) fun hr R4 hhr m4 => ?_
  up m4 [hk hN hf hc hg hm ha hlo hwr]
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hk hf (enc_get_put _) hhr (enc_get_put _) (by rop)
    (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hadd2) fun b R5 hb m5 => ?_
  up m5 [hk hN hf hc hg hm ha hlo hwr hhr]
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hk hb (enc_get_put _) hm (enc_get_put _) (by rop)
    (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hmin2) fun hi R6 hhi m6 => ?_
  up m6 [hk hN hf hc hg hm ha hlo hwr hhr hb]
  refine hkk fg R6 lo hi ⟨#[], by simp⟩ (GExt.refl _) hfo (fun h => m6 (m5 (m4 (m3 (m2 (m1 h)))))) ?_
  simp only [List.mapM_cons, List.mapM_nil, hlo, hhi]
  rfl

/-- **`lamB`'s group mask and `whereB`**: `mapB .lt k (wordsB k 0) cD` has the constant on the left, so it is the model's
    `colMap .first K cD cD [] [(.lt, 0)]` (`colMap_const_eq_left`: `.lt.eval 0 w` is the post step's own); `whereB` of that
    mask answers the count `K` and the positions `sel` (`WhereAgree` against `whereCol`, as `keepB_builds`' `hW`). `kk`
    continues with the registers of `K` and `sel`. -/
theorem lamMask_builds {kv K : USize} {z ce e sel : Enc} {k cD : Nat} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : Nat × Nat → Bld (Array Nat)}
    (hk : rs[k]? = some (.size kv)) (hc : rs[cD]? = some (Reg.put ce)) (hz : colConst kv 0 = .ok z)
    (hkn : ∃ o, colMap .lt kv z ce = .ok o) (he : colMap .first kv ce ce .i64 .i64 [] [(.lt, 0)] = .ok e)
    (hwh : whereCol kv e = .ok (K, sel)) (hW : WhereAgree kv K e sel) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (a b : Nat), (∃ y, fg2.1 = fg.1 ++ y) →
      GExt I fg fg2 → Ordered fg2.1 → Extends rs R → [a, b].mapM (fun i => R[i]?) = some [.size K, Reg.put sel] →
      ∃ fg', Builds abiOf I fg2 fg' (kk (a, b)) R out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let p ← whereB k (← mapB .lt k (← wordsB k 0) cD)
      kk p) rs out := by
  obtain ⟨o, ho⟩ := hkn
  obtain ⟨f1, ho'⟩ := colMap_kscan ho
  obtain rfl : o = e := colMap_const_eq_left hz ho he (fun w v h => by simpa [Op.eval] using h)
  obtain ⟨zc2, pc, ixc, ix1c, zrc, onec, cutc, fo, ixf, cutf, f2, hz2, hp2, hf2, hK2, hix2, hs2, hzr, hone2, hcut, hg2,
    hrt⟩ := hW
  refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds hk (by rw [← Rel.colConst_eq]; exact hz)) fun wr R1 hwr m1 => ?_
  up m1 [hk hc]
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hk hwr (enc_get_put _) hc (enc_get_put _) (by rop)
    (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) ho') fun mr R2 hmr m2 => ?_
  up m2 [hk hc hwr]
  refine Builds.bind2F (Free.whereB _ _) (whereB_builds hk (by simp [hmr, enc_get_put]) hz2 hp2 hf2 hK2 hix2 hs2 hzr
    hone2 hcut hg2 hrt) fun kr sr R3 hk3 hsr3 hE3 => ?_
  refine hkk fg R3 kr sr ⟨#[], by simp⟩ (GExt.refl _) hfo (fun h => hE3 (m2 (m1 h))) ?_
  simp only [List.mapM_cons, List.mapM_nil, hk3, hsr3]
  rfl

/-- **`lamB`'s tail**: the kept groups' first rows `iD` (`kgather` of `f` at `sel`, then of `p` at that), the keys `gD` =
    `D` gathered at `iD`, the bounds gathered at `sel`, the payload `Pv` (`pay`'s registers after its count `pn`)
    relocated by `withRegs` and `repath`ed; `canonT` of that table builds `Tab.canon` of the model's `⟨M, gD, ⟨pn, lo',
    hi', Pv⟩⟩` (`hc`; `hcan` the kernel facts `canonT_builds` asks of it). `kk` continues with a table of `T`'s shape. -/
theorem lamTail_builds {A B : Obj} {Mv Nv kv nv pn : USize} {D : Vals A nv} {Pv : Vals B pn} {lo hi : Arr .i64 kv}
    {lo' hi' : Arr .i64 Mv} {gD : Vals A Mv} {T : Tab A (.arr B)} {X rv : Cols} {se fe pe t1 iD : Enc}
    {rM rsel rk rf rN rp rn rlo rhi : Nat} {pay : Array Nat} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hX : ColsOf A X) (hrv : ColsOf B rv)
    (hM : rs[rM]? = some (.size Mv)) (hsel : rs[rsel]? = some (Reg.put se)) (hk : rs[rk]? = some (.size kv))
    (hf : rs[rf]? = some (Reg.put fe)) (hN : rs[rN]? = some (.size Nv)) (hp : rs[rp]? = some (Reg.put pe))
    (hn : rs[rn]? = some (.size nv)) (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some D.regVals)
    (hpay : pay.toList.mapM (fun i => rs[i]?) = some (.size pn :: Pv.regVals))
    (hlo : rs[rlo]? = some (Reg.put lo.enc)) (hhi : rs[rhi]? = some (Reg.put hi.enc))
    (hg1 : kgather Mv se kv fe = .ok t1) (hg2 : kgather Mv t1 Nv pe = .ok iD) (hgD : ValsB.gather Mv iD D = .ok gD)
    (hglo : Arr.gather Mv se lo = .ok lo') (hghi : Arr.gather Mv se hi = .ok hi')
    (hcan : CanPre (⟨Mv, gD, ⟨pn, lo', hi', Pv⟩⟩ : Tab A (.arr B)))
    (hc : Tab.canon (⟨Mv, gD, ⟨pn, lo', hi', Pv⟩⟩ : Tab A (.arr B)) = .ok T) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (R : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → Extends rs R → ColsOf A U.key → ColsOf (.arr B) U.val →
      U.regs.mapM (fun i => R[i]?) = some (.size T.n :: (T.key.regVals ++ T.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) R out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let iD ← gatherB rM (← gatherB rM rsel rk rf) rN rp
      let (pv, _) ← withRegs rv (pay.toList.drop 1)
      let U ← canonT ⟨rM, ← gatherCols rM iD rn X,
        [.arr "" (← nth pay 0 "if") (← gatherB rM rsel rk rlo) (← gatherB rM rsel rk rhi) (← repath B ".e" pv)]⟩
      kk U) rs out := by
  obtain ⟨a0, as, hpl⟩ : ∃ a0 as, pay.toList = a0 :: as := by
    cases hl : pay.toList with
    | nil => rw [hl] at hpay; simp at hpay
    | cons a as => exact ⟨a, as, rfl⟩
  have hpay' := hpay
  rw [hpl] at hpay'
  obtain ⟨ha0, hras⟩ := mapM_get_cons hpay'
  have hdrop : pay.toList.drop 1 = as := by rw [hpl]; rfl
  have hn0 : pay[0]? = some a0 := by rw [← Array.getElem?_toList, hpl]; rfl
  obtain ⟨pv, hw, hpvc, hpvr, -⟩ := withRegs_colsOf B hrv as [] (by rw [omapM_length hras, ColsOf.regs_length hrv Pv])
  rw [List.append_nil] at hw
  have hglo' : kgather Mv se kv lo.enc = .ok lo'.enc := ColB.gather_kgather (o := false) (x := lo) (y := lo') hglo
  have hghi' : kgather Mv se kv hi.enc = .ok hi'.enc := ColB.gather_kgather (o := false) (x := hi) (y := hi') hghi
  simp only [hdrop, hw, pure_bind, nth_of hn0]
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hM hsel hk hf hg1) fun s1 R1 hs1 m1 => ?_
  up m1 [hM hsel hk hf hN hp hn hlo hhi ha0]
  have hx1 := mapM_extends m1 hx
  have hras1 := mapM_extends m1 hras
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hM hs1 hN hp hg2) fun s2 R2 hs2 m2 => ?_
  up m2 [hM hsel hk hf hN hp hn hlo hhi ha0 hs1]
  have hx2 := mapM_extends m2 hx1
  have hras2 := mapM_extends m2 hras1
  obtain ⟨z, hz, hsc⟩ := hcan
  refine gatherCols_builds A (x := D) (y := gD) hX hx2 hM hs2 hn hgD hfo ?_
  intro fg3 cs' ys3 he3 hf3 ho3 hs3 hr3
  have mg : Extends R2 (R2 ++ ys3) := fun h => get_app h
  up mg [hM hsel hk hf hN hp hn hlo hhi ha0 hs1 hs2]
  have hras3 := mapM_extends mg hras2
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hM hsel hk hlo hglo')
    fun s3 R3 hs3' m3 => ?_
  up m3 [hM hsel hk hf hN hp hn hlo hhi ha0 hs1 hs2]
  have hras4 := mapM_extends m3 hras3
  have hr4 := mapM_extends m3 hr3
  refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hM hsel hk hhi hghi')
    fun s4 R4 hs4' m4 => ?_
  up m4 [hM hsel hk hf hN hp hn hlo hhi ha0 hs1 hs2 hs3']
  have hras5 := mapM_extends m4 hras4
  have hr5 := mapM_extends m4 hr4
  refine repath_builds (A := B) hpvc fun pv' hpv' hpvr' => ?_
  refine canonT_builds (R := (⟨Mv, gD, ⟨pn, lo', hi', Pv⟩⟩ : Tab A (.arr B))) (R' := T) h63 (ColsOf.shape A hX hs3)
    ⟨"", a0, s3, s4, pv', rfl, hpv'⟩ ?_ hc hz hsc (ho3) ?_
  · show (rM :: Cols.regs (cs' ++ [Col.arr "" a0 s3 s4 pv'])).mapM _ = some (.size Mv :: (gD.regVals ++
      ([.size pn, Reg.put lo'.enc, Reg.put hi'.enc] ++ Pv.regVals)))
    rw [Cols.regs_append]
    refine omapM_cons.mpr ⟨_, _, hM, omapM_append_mk hr5 ?_, rfl⟩
    simp only [Cols.regs, Col.regs, List.append_nil]
    refine omapM_cons.mpr ⟨_, _, ha0, omapM_cons.mpr ⟨_, _, hs3', omapM_cons.mpr ⟨_, _, hs4', ?_, rfl⟩, rfl⟩, rfl⟩
    rw [hpvr', hpvr]; exact hras5
  · intro fg4 U ys4 he4 hf4 ho4 hsk hsv hU
    obtain ⟨e1, h1⟩ := he3
    obtain ⟨e2, h2⟩ := he4
    exact hkk fg4 U _ ⟨e1 ++ e2, by rw [h2, h1, Array.append_assoc]⟩ (hf3.trans hf4) ho4
      (fun h => get_app (m4 (m3 (mg (m2 (m1 h)))))) (ColsOf.shape A hX (hsk.trans hs3))
      (ColsOf.shape (.arr B) ⟨"", a0, s3, s4, pv', rfl, hpv'⟩ hsv) hU

/-! # `lamB`'s body: `Grows` and `Typed`

`lamB B n X R` is `funV n X [R] (lamBody B)`: `funV_builds` takes `hb` (`Grows`) and `hty` (via `Typed.cloTys`) of the
body, `Typed.funV` the typing at every `m` below the captured registers. -/

/-- The first two builders each push an instruction. Typing ensures the continuation preserves the prefix. -/
private theorem typedTwoSteps {α β γ : Type} {m : Nat} {P : α → Prop} {Q : β → Prop} {R : γ → Prop}
    {b : Bld α} {c : α → Bld β} {k : α → β → Bld γ}
    (hb : Typed m P b) (pb : Pushes 1 b) (hc : ∀ a, P a → Typed m Q (c a))
    (pc : ∀ a, Pushes 1 (c a)) (hk : ∀ a, P a → ∀ x, Q x → Typed m R (k a x)) :
    Typed m R (b >>= fun a => c a >>= k a) ∧ (m = 0 → Pushes 2 (b >>= fun a => c a >>= k a)) := by
  refine ⟨hb.bind fun a ha => (hc a ha).bind fun x hx => hk a ha x hx, ?_⟩
  rintro rfl is n fs gs pre y s h
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, is1, n1, fs1, gs1, pre1⟩, h1, h⟩ := bind_ok h
  rw [StateT.run_bind] at h
  obtain ⟨⟨x, is2, n2, fs2, gs2, pre2⟩, h2, h⟩ := bind_ok h
  obtain ⟨_, _, _, _, _, ha, _⟩ := hb _ _ _ _ _ _ _ (Nat.zero_le _) h1
  obtain ⟨_, _, _, _, _, hx, _⟩ := hc a ha _ _ _ _ _ _ _ (Nat.zero_le _) h2
  have hn1 := pb _ _ _ _ _ _ _ h1
  have hn2 := pc a _ _ _ _ _ _ _ h2
  have hn3 := Pushes.typed (hk a ha x hx) _ _ _ _ _ _ _ h
  dsimp only at hn1 hn2 hn3
  omega

/-- `catB` pushes its first `call1`. -/
theorem Pushes.catB (n₁ n₂ : Nat) : Pushes 1 (Plan.catB n₁ n₂) := by
  unfold Plan.catB
  exact ((Pushes.call1 _ _).bind fun _ => Pushes.typed ((Typed.posB (m := 0)).bind fun _ hp =>
    (Typed.call1 fun _ _ => Nat.zero_le _).bind fun _ _ => Typed.constB.bind fun _ hz =>
    (Typed.mapB (Nat.zero_le _) hp hz).bind fun _ _ => Typed.pure (Q := fun _ => True) trivial)).le (by omega)

/-- The lambda body is typed and emits at least two instructions, so its plan function is never spliced. -/
theorem lamB_body_steps (B : Obj) :
    (∀ n X Ts, Grows I (lamBody B n X Ts)) ∧
      ∀ m n X Ts, m ≤ n → AllGe m (Cols.regs X) → AllGe m (Ts.flatMap TabB.regs) →
        Typed m (fun U => AllGe m U.regs) (lamBody B n X Ts) ∧ (m = 0 → Pushes 2 (lamBody B n X Ts)) := by
  refine ⟨fun n X Rs => ?_, fun m n X Rs hn hX hR => ?_⟩
  · unfold lamBody
    rcases Rs with _ | ⟨R', _ | ⟨R2, Rs'⟩⟩
    · exact Grows.throw _
    · refine (Grows.canonT R').bind fun r => (Grows.catB _ _).bind fun ⟨N, sh⟩ => ?_
      refine (Grows.lit _).bind fun l => (Grows.call1 _ _).bind fun c => (Grows.guard _ _ _).bind fun _ => ?_
      refine (Grows.concatB (Col.sizes X + 1) _ _ _ _ _ _ (Nat.lt_succ_self _)).bind fun cc =>
        (Grows.ascSeenB _ _).bind fun ⟨k, g, f, p⟩ => ?_
      refine (Grows.u64B _).bind fun u => (Grows.constB _ _).bind fun nc => (Grows.mapB _ _ _ _ _ _ _ _).bind
        fun c1 => (Grows.scatterB _ _ _ _ _ _).bind fun cD => (Grows.lit _).bind fun z => (Grows.call1 _ _).bind
        fun e => (Grows.ite ?_ ?_).bind fun pay => ?_
      · rw [regsOf_eq, pure_bind]; exact Grows.pure _
      · refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun s1 => (Grows.wordsB _ _).bind fun w0 =>
          (Grows.mapB _ _ _ _ _ _ _ _).bind fun ix => (Grows.gatherCols _ _ _ _).bind fun gc => ?_
        rw [regsOf_eq, pure_bind]; exact Grows.pure _
      refine (Grows.nth _ _ _).bind fun p0 => (Grows.u64B _).bind fun u2 => (Grows.constB _ _).bind fun mm =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun s2 => (Grows.mapB _ _ _ _ _ _ _ _).bind fun lo =>
        (Grows.wordsB _ _).bind fun w1 => (Grows.scatterB _ _ _ _ _ _).bind fun sc =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun s3 => (Grows.mapB _ _ _ _ _ _ _ _).bind fun hi =>
        (Grows.wordsB _ _).bind fun w2 => (Grows.mapB _ _ _ _ _ _ _ _).bind fun s4 =>
        (Grows.whereB _ _).bind fun ⟨M, sel⟩ => ?_
      refine (Grows.gatherB _ _ _ _).bind fun t1 => (Grows.gatherB _ _ _ _).bind fun iD =>
        (Grows.withRegs _ _).bind fun ⟨pv, rest⟩ => (Grows.gatherCols _ _ _ _).bind fun gX =>
        (Grows.nth _ _ _).bind fun p1 => (Grows.gatherB _ _ _ _).bind fun lo' => (Grows.gatherB _ _ _ _).bind
        fun hi' => (Grows.repath _ _ _).bind fun pv' => Grows.canonT _
    · exact Grows.throw _
  · unfold lamBody
    rcases Rs with _ | ⟨R', _ | ⟨R2, Rs'⟩⟩
    · dsimp only; exact ⟨Typed.throw _, fun _ => Pushes.throw _⟩
    · dsimp only
      have hR1 : AllGe m (TabB.regs R') := fun a ha => hR a (by simpa using ha)
      refine typedTwoSteps (Typed.canonT R' hR1) (Pushes.canonT R')
        (fun r hr => Typed.catB hn (hr _ (by simp [TabB.regs]))) (fun r => Pushes.catB n r.n) ?_
      rintro r hr ⟨N, sh⟩ ⟨hN, hsh⟩
      have hrn : m ≤ r.n := hr _ (by simp [TabB.regs])
      have hrk : AllGe m (Cols.regs r.key) := fun a ha => hr a (by simp [TabB.regs, Cols.regs_append, ha])
      have hrv : AllGe m (Cols.regs r.val) := fun a ha => hr a (by simp [TabB.regs, Cols.regs_append, ha])
      dsimp only
      refine (Typed.lit _).bind fun l hl => (Typed.call1 (args := #[N, l]) ?_).bind fun c hc =>
        (Typed.guard hc (as := #[N]) ?_).bind fun _ _ => ?_
      · intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
      · intro a ha; simp at ha; subst ha; exact hN
      refine (Typed.concatBOf (S := []) (Col.sizes X + 1) N n r.n sh X r.key (Nat.lt_succ_self _) (.inl hN) hn hrn hX
        hrk).bind fun cc hcc => ?_
      refine (Typed.ascSeenB cc hN fun a ha => (hcc a ha).resolve_right (by simp)).bind
        fun ⟨k, g, f, p⟩ ⟨hk, hg, hf, hp⟩ => ?_
      dsimp only
      refine Typed.u64B.bind fun u hu => Typed.constB.bind fun nc hnc => ?_
      refine (Typed.mapB hN hp hnc).bind fun c1 hc1 => Typed.scatterB.bind fun cD hcD => ?_
      refine (Typed.lit _).bind fun z hz => (Typed.call1 (args := #[r.n, z]) ?_).bind fun e he => ?_
      · intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
      refine (Typed.ite he ?_ ?_).bind fun pay hpay => ?_
      · rw [regsOf_eq, pure_bind]
        exact Typed.pure fun a ha => by
          simp at ha; rcases ha with rfl | ha
          · exact hrn
          · exact hrv a ha
      · refine (Typed.mapB hN hp hnc).bind fun s1 hs1 => Typed.wordsB.bind fun w0 hw0 =>
          (Typed.mapB hN hs1 hw0).bind fun ix hix => (Typed.gatherCols hN r.n r.val hrn hrv).bind fun gc hgc => ?_
        rw [regsOf_eq, pure_bind]
        exact Typed.pure fun a ha => by
          simp at ha; rcases ha with rfl | ha
          · exact hN
          · exact hgc a ha
      refine (Typed.nth hpay 0 _).bind fun p0 hp0 => Typed.u64B.bind fun u2 hu2 =>
        Typed.constB.bind fun mm hmm => ?_
      refine (Typed.mapB hk hf hcD).bind fun s2 hs2 => (Typed.mapB hk hs2 hmm).bind fun lo hlo => ?_
      refine Typed.wordsB.bind fun w1 hw1 => Typed.scatterB.bind fun sc hsc =>
        (Typed.mapB hk hf hsc).bind fun s3 hs3 => (Typed.mapB hk hs3 hmm).bind fun hi hhi => ?_
      refine Typed.wordsB.bind fun w2 hw2 => (Typed.mapB hk hw2 hcD).bind fun s4 hs4 =>
        (Typed.whereB hk hs4).bind fun ⟨M, sel⟩ ⟨hM, hsel⟩ => ?_
      dsimp only
      refine Typed.gatherB.bind fun t1 ht1 => Typed.gatherB.bind fun iD hiD => ?_
      refine (Typed.withRegs r.val (pay.toList.drop 1) fun a ha =>
        hpay a (Array.mem_toList_iff.1 (List.mem_of_mem_drop ha))).bind fun ⟨pv, rest⟩ ⟨hpv, hrest⟩ => ?_
      dsimp only
      refine (Typed.gatherCols hM n X hn hX).bind fun gX hgX => (Typed.nth hpay 0 _).bind fun p1 hp1 =>
        Typed.gatherB.bind fun lo' hlo' => Typed.gatherB.bind fun hi' hhi' =>
        (Typed.repath B ".e" pv hpv).bind fun pv' hpv' => Typed.canonT _ fun a ha => ?_
      simp [TabB.regs, Cols.regs, Col.regs, Cols.regs_append] at ha
      rcases ha with rfl | ha | rfl | rfl | rfl | ha <;> first | assumption | exact hgX _ ha | exact hpv' _ ha
    · dsimp only; exact ⟨Typed.throw _, fun _ => Pushes.throw _⟩

theorem lamB_body (B : Obj) :
    (∀ n X Ts, Grows I (lamBody B n X Ts)) ∧
      ∀ m n X Ts, m ≤ n → AllGe m (Cols.regs X) → AllGe m (Ts.flatMap TabB.regs) →
        Typed m (fun U => AllGe m U.regs) (lamBody B n X Ts) :=
  ⟨(lamB_body_steps B).1, fun m n X Ts hn hX hR => ((lamB_body_steps (I := fun _ => True) B).2 m n X Ts hn hX hR).1⟩

theorem Pushes.lamBody (B : Obj) (n : Nat) (X : Cols) (Ts : List TabB) : Pushes 2 (lamBody B n X Ts) :=
  ((lamB_body_steps (I := fun _ => True) B).2 0 n X Ts (Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)).2 rfl

/-- A bound table's registers split: the count, then `Cols.regs` of its key and value sides. -/
theorem TabB.regs_read {A B : Obj} {U : TabB} {rs : Array Val} {nv : USize} {X : Vals A nv} {Y : Vals B nv}
    (hk : ColsOf A U.key)
    (h : U.regs.mapM (fun i => rs[i]?) = some (.size nv :: (X.regVals ++ Y.regVals))) :
    rs[U.n]? = some (.size nv) ∧ (Cols.regs U.key).mapM (fun i => rs[i]?) = some X.regVals ∧
      (Cols.regs U.val).mapM (fun i => rs[i]?) = some Y.regVals := by
  obtain ⟨hn, h⟩ := mapM_get_cons (by simpa [TabB.regs] using h)
  obtain ⟨v1, v2, h1, h2, he⟩ := omapM_append (by simpa [Cols.regs_append] using h)
  have hl := omapM_length h1
  rw [ColsOf.regs_length hk X] at hl
  obtain ⟨rfl, rfl⟩ := List.append_inj he.symm hl.symm
  exact ⟨hn, h1, h2⟩

/-- **`lamB` after its payload**: the bounds `lo`, `hi` (`lamLoHi_builds`), the group mask (`lamMask_builds`), the tail
    (`lamTail_builds`), the payload `pay` (count `pn`, rows `Pv`) and its count column `m` (`mc`) read in `rs`. -/
theorem lamPost_builds {A B : Obj} {Mv Nv kv nv pn : USize} {D : Vals A nv} {Pv : Vals B pn} {lo hi : Arr .i64 kv}
    {lo' hi' : Arr .i64 Mv} {gD : Vals A Mv} {T : Tab A (.arr B)} {X rv : Cols}
    {fe ce ge pe mc w1 hh zk e se t1 iD lo0 hi0 : Enc} {k cD f g p rN rn m : Nat} {pay : Array Nat}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hX : ColsOf A X) (hrv : ColsOf B rv)
    (hk : rs[k]? = some (.size kv)) (hN : rs[rN]? = some (.size Nv)) (hf : rs[f]? = some (Reg.put fe))
    (hcD : rs[cD]? = some (Reg.put ce)) (hg : rs[g]? = some (Reg.put ge)) (hp : rs[p]? = some (Reg.put pe))
    (hm : rs[m]? = some (Reg.put mc)) (hn : rs[rn]? = some (.size nv))
    (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some D.regVals)
    (hpay : pay.toList.mapM (fun i => rs[i]?) = some (.size pn :: Pv.regVals))
    (hlo : colMap .add kv fe ce .i64 .i64 [] [] = .ok lo0)
    (hmin : ∃ f2, kscan .min false .i64 .i64 kv none [(kv, lo0), (kv, mc)] [] [] = .ok (lo.enc, f2))
    (hw : colConst Nv 1 = .ok w1) (hsc : kscatter .add Nv ge w1 kv 0 = .ok hh)
    (hhi : colMap .add kv fe hh .i64 .i64 [] [] = .ok hi0)
    (hmin2 : ∃ f4, kscan .min false .i64 .i64 kv none [(kv, hi0), (kv, mc)] [] [] = .ok (hi.enc, f4))
    (hz : colConst kv 0 = .ok zk) (hkn : ∃ o, colMap .lt kv zk ce = .ok o)
    (he : colMap .first kv ce ce .i64 .i64 [] [(.lt, 0)] = .ok e) (hwh : whereCol kv e = .ok (Mv, se))
    (hW : WhereAgree kv Mv e se)
    (hg1 : kgather Mv se kv fe = .ok t1) (hg2 : kgather Mv t1 Nv pe = .ok iD) (hgD : ValsB.gather Mv iD D = .ok gD)
    (hglo : Arr.gather Mv se lo = .ok lo') (hghi : Arr.gather Mv se hi = .ok hi')
    (hcan : CanPre (⟨Mv, gD, ⟨pn, lo', hi', Pv⟩⟩ : Tab A (.arr B)))
    (hc : Tab.canon (⟨Mv, gD, ⟨pn, lo', hi', Pv⟩⟩ : Tab A (.arr B)) = .ok T) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (R : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → Extends rs R → ColsOf A U.key → ColsOf (.arr B) U.val →
      U.regs.mapM (fun i => R[i]?) = some (.size T.n :: (T.key.regVals ++ T.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) R out) :
    ∃ fg', Builds abiOf I fg fg' (do
      let lo ← mapB .min k (← mapB .add k f cD) m
      let hi ← mapB .min k (← mapB .add k f (← scatterB .add rN g (← wordsB rN 1) k)) m
      let s ← whereB k (← mapB .lt k (← wordsB k 0) cD)
      let iD ← gatherB s.1 (← gatherB s.1 s.2 k f) rN p
      let v ← withRegs rv (pay.toList.drop 1)
      let U ← canonT ⟨s.1, ← gatherCols s.1 iD rn X,
        [.arr "" (← nth pay 0 "if") (← gatherB s.1 s.2 k lo) (← gatherB s.1 s.2 k hi) (← repath B ".e" v.1)]⟩
      kk U) rs out := by
  obtain ⟨f2, hmin⟩ := hmin
  obtain ⟨f4, hmin2⟩ := hmin2
  obtain ⟨f1, hadd⟩ := colMap_kscan hlo
  obtain ⟨f3, hadd2⟩ := colMap_kscan hhi
  refine lamLoHi_builds hk hN hf hcD hg hm hadd hmin hw hsc hadd2 hmin2 hfo ?_
  intro fg2 R1 a b he1 hg1' ho1 hx1 hrd
  obtain ⟨hra, hrd⟩ := mapM_get_cons hrd
  obtain ⟨hrb, -⟩ := mapM_get_cons hrd
  refine lamMask_builds (fg := fg2) (rs := R1) (hx1 hk) (hx1 hcD) hz hkn he hwh hW ho1 ?_
  intro fg3 R2 rM rsel he2 hg2' ho2 hx2 hrd2
  obtain ⟨hrM, hrd2⟩ := mapM_get_cons hrd2
  obtain ⟨hrsel, -⟩ := mapM_get_cons hrd2
  obtain ⟨e1, h1⟩ := he1
  obtain ⟨e2, h2⟩ := he2
  dsimp only
  refine lamTail_builds (fg := fg3) (rs := R2) h63 hX hrv hrM hrsel (hx2 (hx1 hk)) (hx2 (hx1 hf)) (hx2 (hx1 hN))
    (hx2 (hx1 hp)) (hx2 (hx1 hn)) (mapM_extends hx2 (mapM_extends hx1 hx)) (mapM_extends hx2 (mapM_extends hx1 hpay))
    (hx2 hra) (hx2 hrb) hg1 hg2 hgD hglo hghi hcan hc ho2 ?_
  intro fg4 U R he3 hg3' ho3 hx3 hUk hUv hrU
  obtain ⟨e3, h3⟩ := he3
  exact hkk fg4 U R ⟨e1 ++ e2 ++ e3, by rw [h3, h2, h1]; simp only [Array.append_assoc]⟩
    ((hg1'.trans hg2').trans hg3') ho3 (fun h => hx3 (hx2 (hx1 h))) hUk hUv hrU

/-- The registers `funV` hands its body: the count `a`, then `xv` (the keys' columns), then `rv` (the table `R`). -/
theorem lamV_reads (rs : Array Val) (a : Val) (xv rv : List Val) :
    (rs ++ ((a :: xv) ++ rv).toArray)[rs.size]? = some a ∧
    (List.range' (rs.size + 1) xv.length).mapM (fun i => (rs ++ ((a :: xv) ++ rv).toArray)[i]?) = some xv ∧
    (List.range' (rs.size + 1 + xv.length) rv.length).mapM (fun i => (rs ++ ((a :: xv) ++ rv).toArray)[i]?) =
      some rv := by
  have e : rs ++ ((a :: xv) ++ rv).toArray = ((rs ++ #[a]) ++ xv.toArray) ++ rv.toArray := by
    simp [Array.append_assoc]
  rw [e]
  have h1 := mapM_range_append (rs ++ #[a]) xv
  have h2 := mapM_range_append ((rs ++ #[a]) ++ xv.toArray) rv
  simp only [Array.size_append, List.size_toArray, List.length_singleton] at h1 h2
  refine ⟨get_app (get_app (by simp)), mapM_extends (fun h => get_app h) h1, h2⟩

/-- **`lamB` builds `Tab.lam`**, up to the kernel facts: the chain of `lamOf D rc` (`rc` the canonical `Rm`) as plan-value
    premises. `lamA`'s (`catB` to `cD`), the payload `ite` (`pn`, `Pv`, `mc` by the branch: `rc.n = 0` the table's own
    payload, else `y` gathered at `ix`), the bounds `lo`, `hi` (`colMap`, clamped by `mc`), the group mask and `whereCol`,
    the tail (`hg1`..`hc`: `Tab.canon` of the kept groups is `T`). `lamOf_steps` discharges them from
    `Tab.lamOf D rc = .ok T` (`lamB_builds_of`). -/
theorem lamB_builds (hcat : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj} {nv N Mv pn : USize}
    {D : Vals A nv} {Rm rc : Tab A B} {T : Tab A (.arr B)} {Z : Vals A N} {Pv : Vals B pn} {X : Cols} {n : Nat}
    {R : TabB} {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    {bs : List (AscKey × Enc)} {bv : List Enc} {kc : Nat} {rr : Enc × Option UInt64}
    {z bp bg bf cm cD nc mc ix s1 w0 pe : Enc} {f1 f2 : Option UInt64}
    {zR w1 hh zk e se t1 iD lo0 hi0 : Enc} {lo hi : Arr .i64 kc.toUSize} {lo' hi' : Arr .i64 Mv} {gD : Vals A Mv}
    (hX : ColsOf A X) (hRk : ColsOf A R.key) (hRv : ColsOf B R.val)
    (hzR : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) Rm.n 0 = .ok zR)
    (hscR : ∀ es vs p k g f, ValsB.cols (A := .prod A B) (Rm.key, Rm.val) = .ok es → kasc Rm.n es = .ok (vs, p) →
      kseen Rm.n ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 Rm.n (some zR) [(Rm.n, zR), (Rm.n, g)] [] [] = .ok r)
    (hlo : colMap .add kc.toUSize bf cD .i64 .i64 [] [] = .ok lo0)
    (hmin : ∃ f2, kscan .min false .i64 .i64 kc.toUSize none [(kc.toUSize, lo0), (kc.toUSize, mc)] [] [] =
      .ok (lo.enc, f2))
    (hw : colConst N 1 = .ok w1) (hscH : kscatter .add N bg w1 kc.toUSize 0 = .ok hh)
    (hhi : colMap .add kc.toUSize bf hh .i64 .i64 [] [] = .ok hi0)
    (hmin2 : ∃ f4, kscan .min false .i64 .i64 kc.toUSize none [(kc.toUSize, hi0), (kc.toUSize, mc)] [] [] =
      .ok (hi.enc, f4))
    (hzk : colConst kc.toUSize 0 = .ok zk) (hknk : ∃ o, colMap .lt kc.toUSize zk cD = .ok o)
    (he : colMap .first kc.toUSize cD cD .i64 .i64 [] [(.lt, 0)] = .ok e) (hwh : whereCol kc.toUSize e = .ok (Mv, se))
    (hW : WhereAgree kc.toUSize Mv e se)
    (hg1 : kgather Mv se kc.toUSize bf = .ok t1) (hg2 : kgather Mv t1 N bp = .ok iD)
    (hgD : ValsB.gather Mv iD D = .ok gD)
    (hglo : Arr.gather Mv se lo = .ok lo') (hghi : Arr.gather Mv se hi = .ok hi')
    (hcan : CanPre (⟨Mv, gD, ⟨pn, lo', hi', Pv⟩⟩ : Tab A (.arr B)))
    (hcT : Tab.canon (⟨Mv, gD, ⟨pn, lo', hi', Pv⟩⟩ : Tab A (.arr B)) = .ok T)
    (hn : rs[n]? = some (.size nv)) (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some D.regVals)
    (hR : R.regs.mapM (fun i => rs[i]?) = some (.size Rm.n :: (Rm.key.regVals ++ Rm.val.regVals)))
    (hrc : Rm.canon = .ok rc) (hcanR : CanPre Rm)
    (hcat' : catRows nv rc.n = .ok N) (hlt : N.toNat < 2 ^ 63) (hconc : ValsB.concat N D rc.key = .ok Z)
    (hbs : ValsB.cols Z = .ok bs) (hka : kasc N bs = .ok (bv, bp))
    (hks : kseen N ((bs.map (·.1)).zip bv) = .ok (kc, bg, bf))
    (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 0 = .ok z)
    (hsc : kscan .max false .i64 .i64 N (some z) [(N, z), (N, bg)] [] [] = .ok rr)
    (hkc : colConst N nv.toUInt64 = .ok nc) (hkn : ∃ o, colMap .lt N bp nc = .ok o)
    (hcm : colMap .first N bp bp .i64 .i64 [] [(.gt, nv.toUInt64)] = .ok cm)
    (hsca : kscatter .add N bg cm kc.toUSize 0 = .ok cD)
    (hpnZ : rc.n = 0 → pn = rc.n) (hPvZ : rc.n = 0 → HEq Pv rc.val)
    (hpnP : rc.n ≠ 0 → pn = N) (hPvP : rc.n ≠ 0 → ∃ y : ValsB false B N, HEq Pv y ∧ ValsB.gather N ix rc.val = .ok y)
    (hmc : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) kc.toUSize pn.toUInt64 = .ok mc)
    (hsub : rc.n ≠ 0 → kscan .sub false .i64 .i64 N none [(N, bp), (N, nc)] [] [] = .ok (s1, f1))
    (hw0 : rc.n ≠ 0 → kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 0 = .ok w0)
    (hmx : rc.n ≠ 0 → kscan .max false .i64 .i64 N none [(N, s1), (N, w0)] [] [] = .ok (ix, f2))
    (hfo : Ordered fg.1) (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val),
      (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 → Ordered fg2.1 → ColsOf A U.key → ColsOf (.arr B) U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size T.n :: (T.key.regVals ++ T.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (lamB B n X R >>= kk) rs out := by
  unfold lamB
  refine funVR_builds (P := fun U => ColsOf A U.key ∧ ColsOf (.arr B) U.val)
    (o := (Val.size T.n :: (T.key.regVals ++ T.val.regVals)).toArray) hx hn hR hfo (lamB_body B).1 ?_ ?_ ?_ ?_ ?_
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk T.key
    have h2 := ColsOf.regs_length hv T.val
    simp [TabB.regs, Cols.regs_append] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' R' hsX hsK hsV hrX hrR
    have hge : AllGe rs.size (Cols.regs cs') := fun a h => by
      rw [hrX, List.mem_range'_1] at h; omega
    have hge' : AllGe rs.size ([R'].flatMap TabB.regs) := fun a h => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
      rw [hrR, List.mem_range'_1] at h; omega
    exact ((lamB_body (I := fun _ => True) B).2 rs.size rs.size cs' [R'] (Nat.le_refl _) hge hge').mono (fun _ _ => trivial)
  · intro cs' R' hsX hsK hsV hrX hrR
    have hX' : ColsOf A cs' := ColsOf.shape _ hX hsX
    have hRk' : ColsOf A R'.key := ColsOf.shape _ hRk hsK
    have hRv' : ColsOf B R'.val := ColsOf.shape _ hRv hsV
    obtain ⟨hnr, hxr, hRr⟩ := lamV_reads rs (.size nv) D.regVals (.size Rm.n :: (Rm.key.regVals ++ Rm.val.regVals))
    have hlx : (Cols.regs X).length = D.regVals.length := ColsOf.regs_length hX D
    have hlR := omapM_length hR
    rw [hlx] at hrX
    rw [hlx, hlR] at hrR
    replace hxr : (Cols.regs cs').mapM (fun i => (rs ++ ((Val.size nv :: D.regVals) ++
        (Val.size Rm.n :: (Rm.key.regVals ++ Rm.val.regVals))).toArray)[i]?) = some D.regVals := by rw [hrX]; exact hxr
    unfold lamBody
    simp only [bind_assoc]
    refine canonT_builds h63 hRk' hRv' (by rw [hrR]; exact hRr) hrc hzR hscR hfo ?_
    intro fg2 x ys1 he1 hgc ho1 hsk hsv hrx
    have hxk : ColsOf A x.key := ColsOf.shape _ hRk' hsk
    have hxv : ColsOf B x.val := ColsOf.shape _ hRv' hsv
    obtain ⟨hnx, hxkr, hxvr⟩ := TabB.regs_read hxk hrx
    have hn1 := get_app (xs := ys1) hnr
    have hxs1 := mapM_extends (fun h => get_app (xs := ys1) h) hxr
    refine lamA_builds hcat h63 (X := D) hX' hxk hn1 hnx hxs1 hxkr hcat' hlt hconc hbs hka hks hz hsc hkc hkn hcm hsca ho1 ?_
    intro fg3 R3 r q c d he2 hg2' ho2 hx2 hrd
    obtain ⟨ra, hrd⟩ := mapM_get_cons hrd
    obtain ⟨rk, hrd⟩ := mapM_get_cons hrd
    obtain ⟨rg, hrd⟩ := mapM_get_cons hrd
    obtain ⟨rf, hrd⟩ := mapM_get_cons hrd
    obtain ⟨rp, hrd⟩ := mapM_get_cons hrd
    obtain ⟨rnc, hrd⟩ := mapM_get_cons hrd
    obtain ⟨rcd, -⟩ := mapM_get_cons hrd
    have hn2 := hx2 hn1
    have hnx2 := hx2 hnx
    have hxs2 := mapM_extends hx2 hxs1
    have hxvr2 := mapM_extends hx2 hxvr
    refine lamPay_builds (hcv := hxv) hnx2 hxvr2 rk ra rp rnc hpnZ hPvZ hpnP hPvP hsub hw0 hmx hmc ho2 ?_
    intro fg4 R4 pay m he3 hg3' ho3 hx3 hpay hm
    refine lamPost_builds (fg := fg4) (rs := R4) h63 hX' hxv (hx3 rk) (hx3 ra) (hx3 rf) (hx3 rcd) (hx3 rg) (hx3 rp) hm
      (hx3 hn2) (mapM_extends hx3 hxs2) hpay hlo hmin hw hscH hhi hmin2 hzk hknk he hwh hW hg1 hg2 hgD hglo hghi hcan hcT
      ho3 ?_
    intro fg5 U R he4 hg4' ho4 hx4 hUk hUv hrU
    exact ⟨fg5, Builds.answerRegs ⟨hUk, hUv⟩ (by rw [tabsRegs_eq])
      (fun who => by simpa using reads_of (who := who) hrU)⟩
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by simpa using hr)

/-! ### peel/step: the pieces of `peelB` (`piB`, `projT`) -/

/-- **`piB` (`π₁`) builds `Tab.outl`**: `canonT` of `⟨n, X, repath (X.take w)⟩`, `Tab.outl X = canon ⟨nv, X, X.1⟩`; the
    kernel facts `canonT_builds` asks of that pre-canon table are premises at it (`hz`, `hsc`). -/
theorem piB_left_builds {A B : Obj} {nv : USize} {X : Vals (.prod A B) nv} {T : Tab (.prod A B) A} {cs : Cols}
    {fg : Array Fun × Array Fun} {rs : Array Val} {n : Nat} {z : Enc} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hcs : ColsOf (.prod A B) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hT : Tab.outl X = .ok T)
    (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 0 = .ok z)
    (hsc : ∀ es vs p k g f, ValsB.cols (A := .prod (.prod A B) A) (X, X.1) = .ok es → kasc nv es = .ok (vs, p) →
      kseen nv ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 nv (some z) [(nv, z), (nv, g)] [] [] = .ok r) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf (.prod A B) U.key → ColsOf A U.val → TabHolds U T (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (piB A B true n cs >>= kk) rs out := by
  obtain ⟨c1, c2, rfl, hc1, hc2⟩ := id hcs
  obtain ⟨cs', hr, hcs', hrg⟩ := repath_eq A (pre := "") hc1
  have htk : (c1 ++ c2).take (objWidth A) = c1 := List.take_left' hc1.length_eq
  unfold piB
  simp only [if_true, htk, hr, bind_assoc, pure_bind]
  rw [Cols.regs_append] at hx
  obtain ⟨h1, h2⟩ := mapM_split (hc1.regs_length X.1) hx
  refine canonT_builds (R := ⟨nv, X, X.1⟩) (R' := T) (T := ⟨n, c1 ++ c2, cs'⟩) (z := z) h63 hcs hcs' ?_ hT hz hsc hfo ?_
  · refine omapM_cons.mpr ⟨_, _, hn, ?_, rfl⟩
    show (Cols.regs (c1 ++ c2 ++ cs')).mapM _ = _
    rw [Cols.regs_append, Cols.regs_append, hrg, List.mapM_append, List.mapM_append, h1, h2]
    simp [h1, ValsB.regVals]
  · intro fg2 U ys he hf ho hk hv hU
    exact hkk fg2 U ys he hf ho (ColsOf.shape _ hcs hk) (ColsOf.shape _ hcs' hv) (by unfold TabHolds tabVals; exact hU)

/-- **`piB` (`π₂`) builds `Tab.outr`**, as `piB_left_builds`. -/
theorem piB_right_builds {A B : Obj} {nv : USize} {X : Vals (.prod A B) nv} {T : Tab (.prod A B) B} {cs : Cols}
    {fg : Array Fun × Array Fun} {rs : Array Val} {n : Nat} {z : Enc} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hcs : ColsOf (.prod A B) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hT : Tab.outr X = .ok T)
    (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 0 = .ok z)
    (hsc : ∀ es vs p k g f, ValsB.cols (A := .prod (.prod A B) B) (X, X.2) = .ok es → kasc nv es = .ok (vs, p) →
      kseen nv ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 nv (some z) [(nv, z), (nv, g)] [] [] = .ok r) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf (.prod A B) U.key → ColsOf B U.val → TabHolds U T (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (piB A B false n cs >>= kk) rs out := by
  obtain ⟨c1, c2, rfl, hc1, hc2⟩ := id hcs
  obtain ⟨cs', hr, hcs', hrg⟩ := repath_eq B (pre := "") hc2
  have htk : (c1 ++ c2).drop (objWidth A) = c2 := List.drop_left' hc1.length_eq
  unfold piB
  simp only [Bool.false_eq_true, if_false, htk, hr, bind_assoc, pure_bind]
  rw [Cols.regs_append] at hx
  obtain ⟨h1, h2⟩ := mapM_split (hc1.regs_length X.1) hx
  refine canonT_builds (R := ⟨nv, X, X.2⟩) (R' := T) (T := ⟨n, c1 ++ c2, cs'⟩) (z := z) h63 hcs hcs' ?_ hT hz hsc hfo ?_
  · refine omapM_cons.mpr ⟨_, _, hn, ?_, rfl⟩
    show (Cols.regs (c1 ++ c2 ++ cs')).mapM _ = _
    rw [Cols.regs_append, Cols.regs_append, hrg, List.mapM_append, List.mapM_append, h1, h2]
    simp [h2, ValsB.regVals]
  · intro fg2 U ys he hf ho hk hv hU
    exact hkk fg2 U ys he hf ho (ColsOf.shape _ hcs hk) (ColsOf.shape _ hcs' hv) (by unfold TabHolds tabVals; exact hU)

/-- **`projT` builds `R ≫ π`**: `piB` (the premise `hpi`, `piB_left_builds` or `piB_right_builds` at `R'.val`), then
    `compB` (`compWithB_builds`). The model's `Tab.comp` is `compWith blockRows`, whose small branch is `compOne`;
    its agreement with `compGroups >>= compFrom` is the premise `hbr` (no lemma states it). -/
theorem projT_builds {K A B C : Obj} {left : Bool} {c : Tab K (.prod A B)} {S : Tab (.prod A B) C} {T : Tab K C}
    {R' : TabB} {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hRk : ColsOf K R'.key) (hRv : ColsOf (.prod A B) R'.val)
    (hR : TabHolds R' c rs) (hcW : c.WF) (hSW : S.WF)
    (hpi : ∀ {kk' : TabB → Bld (Array Nat)} {out' : Array Val},
      (∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
        Ordered fg2.1 → ColsOf (.prod A B) U.key → ColsOf C U.val → TabHolds U S (rs ++ ys) →
        ∃ fg', Builds abiOf I fg2 fg' (kk' U) (rs ++ ys) out') →
      ∃ fg', Builds abiOf I fg fg' (piB A B left R'.n R'.val >>= kk') rs out')
    (hbr : (c.compGroups S >>= Tab.compFrom Tab.blockRows c S) = .ok T) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf K W.key → ColsOf C W.val → TabHolds W T (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (projT A B left R' >>= kk) rs out := by
  unfold projT
  simp only [bind_assoc]
  refine hpi (kk' := fun S' => compB R' S' >>= kk) ?_
  intro fg2 S' ys he hf ho hSk hSv hS
  have hR2 : TabHolds R' c (rs ++ ys) := mapM_extends (fun h => get_app h) hR
  have := compWithB_builds hc h63 K (.prod A B) C (bound := Tab.blockRows) (packT_tabSpecWF h63) hcW hSW hRk hRv hSk hSv
    hR2 hS hbr ho (kk := kk) (out := out) (fun fg3 W ys3 he3 hf3 ho3 hWk hWv hW => by
      have := hkk fg3 W (ys ++ ys3) (FExt.trans he he3) (hf.trans hf3) ho3 (ColsOf.shape _ hRk hWk)
        (ColsOf.shape _ hSv hWv) (by simpa [Array.append_assoc] using hW)
      simpa [Array.append_assoc] using this)
  exact this

/-- The count register and the key and value registers of a table `T` that holds `X` read as `X`'s. -/
theorem TabHolds.parts {A B : Obj} {T : TabB} {X : Tab A B} {rs : Array Val} (hk : ColsOf A T.key) (h : TabHolds T X rs) :
    rs[T.n]? = some (.size X.n) ∧ (Cols.regs T.key).mapM (fun i => rs[i]?) = some X.key.regVals ∧
      (Cols.regs T.val).mapM (fun i => rs[i]?) = some X.val.regVals := by
  have hRe : T.regs = T.n :: (Cols.regs T.key ++ Cols.regs T.val) := by simp [TabB.regs, Cols.regs_append]
  unfold TabHolds tabVals at h
  rw [hRe] at h
  obtain ⟨hn, h⟩ := mapM_get_cons h
  obtain ⟨h1, h2⟩ := mapM_split (ColsOf.regs_length hk X.key) h
  exact ⟨hn, h1, h2⟩

/-- **`projT` (`π₁`) builds `R ≫ π₁`**: `projT_builds` with `hpi` from `piB_left_builds` (`hz`, `hsc` its kernel facts at
    `R.val`). -/
theorem projT_left_builds {K A B : Obj} {c : Tab K (.prod A B)} {So : Tab (.prod A B) A} {T : Tab K A} {R' : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val} {z : Enc}
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hRk : ColsOf K R'.key) (hRv : ColsOf (.prod A B) R'.val)
    (hR : TabHolds R' c rs) (hcW : c.WF) (hSo : Tab.outl c.val = .ok So)
    (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) c.n 0 = .ok z)
    (hsc : ∀ es vs p k g f, ValsB.cols (A := .prod (.prod A B) A) (c.val, c.val.1) = .ok es → kasc c.n es = .ok (vs, p) →
      kseen c.n ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 c.n (some z) [(c.n, z), (c.n, g)] [] [] = .ok r)
    (hbr : (c.compGroups So >>= Tab.compFrom Tab.blockRows c So) = .ok T) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf K W.key → ColsOf A W.val → TabHolds W T (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (projT A B true R' >>= kk) rs out := by
  obtain ⟨hn, -, hx⟩ := TabHolds.parts hRk hR
  exact projT_builds hc h63 hRk hRv hR hcW (Tab.outl_wf hSo hcW.2)
    (fun h => piB_left_builds h63 hRv hn hx hSo hz hsc hfo h) hbr hfo hkk

/-- **`projT` (`π₂`) builds `R ≫ π₂`**, as `projT_left_builds`. -/
theorem projT_right_builds {K A B : Obj} {c : Tab K (.prod A B)} {Sr : Tab (.prod A B) B} {T : Tab K B} {R' : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val} {z : Enc}
    (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hRk : ColsOf K R'.key) (hRv : ColsOf (.prod A B) R'.val)
    (hR : TabHolds R' c rs) (hcW : c.WF) (hSr : Tab.outr c.val = .ok Sr)
    (hz : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) c.n 0 = .ok z)
    (hsc : ∀ es vs p k g f, ValsB.cols (A := .prod (.prod A B) B) (c.val, c.val.2) = .ok es → kasc c.n es = .ok (vs, p) →
      kseen c.n ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 c.n (some z) [(c.n, z), (c.n, g)] [] [] = .ok r)
    (hbr : (c.compGroups Sr >>= Tab.compFrom Tab.blockRows c Sr) = .ok T) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf K W.key → ColsOf B W.val → TabHolds W T (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (projT A B false R' >>= kk) rs out := by
  obtain ⟨hn, -, hx⟩ := TabHolds.parts hRk hR
  exact projT_builds hc h63 hRk hRv hR hcW (Tab.outr_wf hSr hcW.2)
    (fun h => piB_right_builds h63 hRv hn hx hSr hz hsc hfo h) hbr hfo hkk

/-! ### `unconsB`, `unsnocB` -/

theorem Grows.sumBoundB (what : String) (n m : Nat) : Grows I (Plan.sumBoundB what n m) := by
  unfold Plan.sumBoundB
  repeat' first
    | with_reducible exact Grows.pure _ | with_reducible exact Grows.lit _ | with_reducible exact Grows.call1 _ _
    | with_reducible exact Grows.guard _ _ _ | (with_reducible refine Grows.bind ?_ (fun _ => ?_))
    | refine Grows.andB ?_ | refine Grows.ite1 ?_ ?_ | dsimp only

theorem Typed.sumBoundB {lv : Nat} {what : String} {n m : Nat} (hn : lv ≤ n) (hm : lv ≤ m) :
    Typed lv (fun _ => True) (Plan.sumBoundB what n m) := by
  unfold Plan.sumBoundB
  repeat' first
    | exact Typed.lit _ | refine Typed.call1 ?_ | refine Typed.pure ?_ | (with_reducible apply Typed.bind (hf := fun _ _ => ?_))
    | refine Typed.andB ?_ ?_ | refine Typed.ite1 ?_ ?_ ?_ | dsimp only
  all_goals first
    | assumption
    | (intro a ha; simp at ha; omega)
    | exact Typed.guard (by assumption) (by intro a ha; simp at ha; omega)

/-- **`sumBoundB` passes where `Tab.uncons`' check does**: the registers hold the counts `nv`, `mv`, `n + m + 1 < 2^63`
    (so no `USize` sum wraps); `k` then runs on the registers it pushed. -/
theorem sumBoundB_builds {fg fg' : Array Fun × Array Fun} {rs : Array Val} {n m : Nat} {nv mv : USize} {what : String}
    {k : Bld (Array Nat)} {out : Array Val} (hn : rs[n]? = some (.size nv)) (hm : rs[m]? = some (.size mv))
    (h1 : nv < 2 ^ 63) (h2 : mv < 2 ^ 63) (h3 : nv + mv + 1 < 2 ^ 63)
    (hk : ∀ R, Extends rs R → Builds abiOf I fg fg' k R out) :
    Builds abiOf I fg fg' (sumBoundB what n m >>= fun _ => k) rs out := by
  unfold sumBoundB
  simp only [bind_assoc]
  refine Builds.litG fun c R1 hc1 m1 => ?_
  up m1 [hn hm]
  refine Builds.call1G (vs := #[.size nv, .size (2 ^ 63)]) (v := .bit true) (by abiK) (by rop) ?_ ?_ rfl
    fun a R3 ha3 m3 => ?_
  · rw [List.mapM_toArray]
    simp [reg, hn, hc1]
    rfl
  · simp [arg]
    exact out_decLt h1
  up m3 [hn hm hc1]
  refine Builds.bind1G (o := Val.bit true) (andB_builds ha3 ?_) fun ok R4 hok4 m4 => ?_
  · simp only [bind_assoc]
    refine Builds.call1G (vs := #[.size mv, .size (2 ^ 63)]) (v := .bit true) (by abiK) (by rop) ?_ ?_ rfl
      fun b R5 hb5 m5 => ?_
    · rw [List.mapM_toArray]
      simp [reg, hm, hc1]
      rfl
    · simp [arg]
      exact out_decLt h2
    up m5 [hn hm hc1]
    refine andB_builds hb5 ?_
    simp only [bind_assoc]
    refine Builds.call1G (vs := #[.size nv, .size mv]) (v := .size (nv + mv)) (by abiK) (by rop) ?_ ?_ rfl
      fun t1 R6 ht6 m6 => ?_
    · rw [List.mapM_toArray]
      simp [reg, hn, hm]
      rfl
    · simp [arg]
      rfl
    up m6 [hc1]
    refine Builds.litG fun one R7 ho7 m7 => ?_
    up m7 [hc1 ht6]
    refine Builds.call1G (vs := #[.size (nv + mv), .size 1]) (v := .size (nv + mv + 1)) (by abiK) (by rop) ?_ ?_ rfl
      fun t2 R8 ht8 m8 => ?_
    · rw [List.mapM_toArray]
      simp [reg, ht6, ho7]
      rfl
    · simp [arg]
      rfl
    up m8 [hc1]
    refine Builds.call1G (vs := #[.size (nv + mv + 1), .size (2 ^ 63)]) (v := .bit true) (by abiK) (by rop) ?_ ?_ rfl
      fun t3 R9 ht9 m9 => Builds.pure fun who => ?_
    · rw [List.mapM_toArray]
      simp [reg, ht8, hc1]
      rfl
    · simp [arg]
      exact out_decLt h3
    · simp [reg, ht9]
      rfl
  · exact Builds.guard hok4 (hk R4 fun h => m4 (m3 (m1 h)))

theorem Free.sumBoundB (what : String) (n m : Nat) : Free (Plan.sumBoundB what n m) := by
  unfold Plan.sumBoundB Plan.andB Plan.ite1 Plan.guard
  free''

/-- The size registers of `Tab.uncons`' check: `n + m + 1 < 2^63` makes `n`, `m` and their `USize` sum plus one lie
    below `2^63`. -/
theorem sumBound_facts (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {n m : USize} (hb : ¬ 2 ^ 63 ≤ n.toNat + m.toNat + 1) :
    n < 2 ^ 63 ∧ m < 2 ^ 63 ∧ n + m + 1 < 2 ^ 63 := by
  have hsz : 2 ^ 63 < USize.size := h63 ▸ USize.toNat_lt_size (2 ^ 63)
  have e1 : (n + m).toNat = n.toNat + m.toNat := by
    rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  have e2 : (n + m + 1).toNat = n.toNat + m.toNat + 1 := by
    rw [USize.toNat_add, e1, USize.toNat_one]; exact Nat.mod_eq_of_lt (by show _ < USize.size; omega)
  refine ⟨USize.lt_iff_toNat_lt.2 (by rw [h63]; omega), USize.lt_iff_toNat_lt.2 (by rw [h63]; omega),
    USize.lt_iff_toNat_lt.2 (by rw [e2, h63]; omega)⟩

/-- The mask `colMap .lt` of two columns holds `0`/`1` words and no null, so `whereCol_agree` applies: `whereB`'s kernel
    chain agrees with `whereCol` on it (`uncons`, `unsnoc`). -/
theorem ltMask_agree {n : USize} (lo hi : Arr .i64 n) {lt K sel : _} (hlt : colMap .lt n lo.enc hi.enc = .ok lt)
    (hw : whereCol n lt = .ok (K, sel)) : WhereAgree n K lt sel := by
  obtain ⟨hs, hv⟩ := colMap_get hlt
  refine whereCol_agree hs (colMap_closed (op := .lt) (by lockstep) hlt).2.2
    (fun i hi' => ?_) hw
  obtain ⟨v, hv, hi''⟩ := hv i hi'
  simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv
  subst hv
  have hne : (QAtomicType.i64 = QAtomicType.u1) = False := by decide
  simp only [hi'', Option.getD_some, hne, if_false]
  cases decide (Rel.Kernel.Op.i ((lo.enc.raw .i64 n)[i]?.getD 0) < Rel.Kernel.Op.i ((hi.enc.raw .i64 n)[i]?.getD 0)) <;>
    simp [Rel.Kernel.Op.w]

/-- `colConst` answers, and a total `op` over the words of a column `sM` of `K` words (no null) against it answers:
    the new bounds of `uncons` (`.add`) and `unsnoc` (`.sub`). -/
theorem constOp_total {op : Rel.Kernel.Op} (hop : ∀ c b, ∃ v, op.eval c b = .ok v) (ho : op ≠ .first) (hn : op ≠ .null)
    {K : USize} (sM : Arr .i64 K) (m : UInt64) : ∃ k o, colConst K m = .ok k ∧ colMap op K sM.enc k = .ok o := by
  obtain ⟨md, pk, hk⟩ := colConst_ok K m
  obtain ⟨o, ho'⟩ := colMap_ok (t := .i64) rfl (Rel.Verify.raw_size_wf rfl sM.wf) (by rw [colConst_raw hk]; simp) sM.plain
    (colConst_plain hk).2 (fun i _ c => hop c _) ho hn
  exact ⟨_, o, hk, ho'⟩

/-- `max(s, 0)` read as the post step `(.max, 0)` (`0` on the left) or as the plan's `.max s 0` (`0` on the right). -/
theorem max_zero_comm (s : UInt64) :
    (if Rel.Kernel.Op.i s < Rel.Kernel.Op.i 0 then (0 : UInt64) else s) =
      (if Rel.Kernel.Op.i 0 < Rel.Kernel.Op.i s then s else 0) := by
  by_cases h1 : Rel.Kernel.Op.i s < Rel.Kernel.Op.i 0
  · rw [if_pos h1, if_neg (Int64.not_lt.2 (Int64.le_of_lt h1))]
  by_cases h2 : Rel.Kernel.Op.i 0 < Rel.Kernel.Op.i s
  · rw [if_neg h1, if_pos h2]
  · have : s = 0 := by
      simpa [Rel.Kernel.Op.i] using
        congrArg Int64.toUInt64 (Int64.le_antisymm (Int64.not_lt.1 h2) (Int64.not_lt.1 h1))
    subst this; simp

/-- **`lamB`'s payload index in kernels**: the model's `colMap .first [(.add, 0 - c), (.max, 0)]` of the grade `bp`
    is the plan's `.sub` against `colConst c`, then `.max` against the zero column (`colMap_first_sub`, `colMap_ok`;
    the words agree by `neg_add_word`, `max_zero_comm`, as `colMap_const_eq`). -/
theorem lamIx_kernels {N : USize} {bp k ix : Enc} {c : UInt64} (hk : colConst N c = .ok k)
    (h : colMap .first N bp bp .i64 .i64 [] [(.add, 0 - c), (.max, 0)] = .ok ix) :
    ∃ s1 f1 w0 f2, kscan .sub false .i64 .i64 N none [(N, bp), (N, k)] [] [] = .ok (s1, f1) ∧
      kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 0 = .ok w0 ∧
      kscan .max false .i64 .i64 N none [(N, s1), (N, w0)] [] [] = .ok (ix, f2) := by
  obtain ⟨o1, ho1⟩ := colMap_first_sub (by simp) h hk
  obtain ⟨f1, hs1⟩ := colMap_kscan ho1
  obtain ⟨md, pk, hz⟩ := colConst_ok N 0
  have hz' := hz
  rw [Rel.colConst_eq] at hz'
  obtain ⟨hzw, hzn⟩ := colConst_plain hz
  obtain ⟨hg1, hg2⟩ := colMap_get ho1
  have hn1 := (colMap_closed (op := .sub) (by lockstep) ho1).2.2
  obtain ⟨o2, ho2⟩ := colMap_ok (op := .max) (t := .i64) rfl hg1 (by rw [colConst_raw hz]; simp)
    hn1 hzn (fun i hi c => ⟨_, rfl⟩)
  obtain ⟨f2, hs2⟩ := colMap_kscan ho2
  have hoi : o2 = ix := by
    obtain ⟨e2, -, -, hsz2, hr2⟩ := colMap_enc ho2 (by lockstep) (by decide) (.inr (by simp [hn1, hzn]))
    obtain ⟨e1, -, -, hsz1, hr1⟩ := colMap_enc h (by simp [kscanStream]) (by decide) (.inl rfl)
    obtain ⟨-, -, -, -, hr0⟩ := colMap_enc ho1 (by lockstep) (by decide) (.inl rfl)
    rw [e2, e1]
    refine congrArg (wordsFoR ·) (Array.ext (by rw [hsz2, hsz1]) fun i h1 h2 => ?_)
    obtain ⟨x, y, v, w, hx, hy, hv, hw, hoi⟩ := hr2 i (by omega)
    obtain ⟨x', y', v', w', hx', -, hv', hw', hei⟩ := hr1 i (by omega)
    obtain ⟨x0, y0, v0, w0, hx0, hy0, hv0, hw0, hoi0⟩ := hr0 i (by omega)
    simp only [chain, List.foldlM_nil, List.foldlM_cons, pure, Except.pure, Except.ok.injEq, bind,
      Except.bind] at hx hy hw hx' hv' hw' hx0 hy0 hw0
    subst hx hy hw hx' hx0 hy0 hw0
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv' hv0
    subst hv' hv0
    have hne : (QAtomicType.i64 = QAtomicType.u1) = False := by decide
    have hiN : i < N.toNat := by omega
    rw [Array.getElem?_eq_getElem h1] at hoi
    rw [Array.getElem?_eq_getElem h2] at hei
    simp only [hne, if_false] at hei hoi hoi0
    rw [colConst_raw hk, Array.getElem?_replicate, if_pos hiN] at hoi0
    rw [hoi0, Option.getD_some, colConst_raw hz, Array.getElem?_replicate, if_pos hiN, Option.getD_some] at hv
    simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at hv
    simp only [Rel.Kernel.Op.eval, Bind.bind, Except.bind, Except.ok.injEq] at hw'
    simp only [Option.getD_some] at hv hw'
    rw [Option.some.inj hoi, Option.some.inj hei]
    subst hv hw'
    rw [neg_add_word]
    exact max_zero_comm _
  exact ⟨o1, f1, _, f2, hs1, hz', hoi ▸ hs2⟩

/-- The group mask `colMap .first K c c [(.lt, 0)]` holds `0`/`1` words and no null: `whereB`'s chain agrees with
    `whereCol` on it (as `ltMask_agree`, `whereC_total`). -/
theorem posMask_agree {K : USize} {c e : Enc} {M : USize} {sel : Enc}
    (h : colMap .first K c c .i64 .i64 [] [(.lt, 0)] = .ok e) (hw : whereCol K e = .ok (M, sel)) :
    WhereAgree K M e sel := by
  obtain ⟨hs, hv⟩ := colMap_post h
  refine whereCol_agree hs (colMap_closed (op := .first) (by lockstep) h).2.2 (fun i hi => ?_) hw
  have := hv i hi
  simp only [Rel.Kernel.Op.eval, Except.ok.injEq] at this
  rw [← this]
  cases decide (Rel.Kernel.Op.i 0 < Rel.Kernel.Op.i ((c.raw .i64 K)[i]?.getD 0)) <;> simp [Rel.Kernel.Op.w]

/-- **`lamB` builds `Tab.lamOf`** (`rc` canonical): `lamB_builds` with the chain of `lamOf` taken from `lamOf_steps`
    (the model runs the plan's payload `ite` and clamp) and the plan-side kernel facts derived (`zMax_ok`, `cat_total`,
    `lamIx_kernels` at `rc.n ≠ 0`, `posMask_agree`, `canOK_total`); left are `CatOff`, `2^63` and the registers. -/
theorem lamB_builds_of (hcat : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A B : Obj} {nv : USize}
    {D : Vals A nv} {Rm rc : Tab A B} {T : Tab A (.arr B)} {X : Cols} {n : Nat} {R : TabB}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hX : ColsOf A X) (hRk : ColsOf A R.key) (hRv : ColsOf B R.val)
    (hl : Tab.lamOf D rc = .ok T)
    (hn : rs[n]? = some (.size nv)) (hx : (Cols.regs X).mapM (fun i => rs[i]?) = some D.regVals)
    (hR : R.regs.mapM (fun i => rs[i]?) = some (.size Rm.n :: (Rm.key.regVals ++ Rm.val.regVals)))
    (hrc : Rm.canon = .ok rc)
    (hfo : Ordered fg.1) (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val),
      (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 → Ordered fg2.1 → ColsOf A U.key → ColsOf (.arr B) U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size T.n :: (T.key.regVals ++ T.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (lamB B n X R >>= kk) rs out := by
  obtain ⟨N, Z, bs, bv, bp, kc, bg, bf, cm, cD, w1, h1, e, sel, t1, iD, pn, Pv, mc, lo0, lo, hi0, hi, M, gD, lo', hi',
    hcat', hlt, hconc, hbs, hka, hks, hcm, hsca, hZ, hP, hmc, hlo0, hlo, hw, hsc, hhi0, hhi, he, hwh, hg1, hg2, hgD,
    hglo, hghi, hcT⟩ := Tab.lamOf_steps hl
  obtain ⟨zR, hzR, hmaxR⟩ := zMax_ok Rm.n
  obtain ⟨z, hz, hmax⟩ := zMax_ok N
  obtain ⟨-, nc, hkc, hkn⟩ := cat_total Z nv.toUInt64 hbs hka
  -- the payload index and its kernels exist only at `rc.n ≠ 0`; elsewhere any words stand in, every premise vacuous
  obtain ⟨ix, s1, f1, w0, f2, hPvP, hsub, hw0, hmx⟩ : ∃ (ix s1 : Enc) (f1 : Option UInt64) (w0 : Enc) (f2 : Option UInt64),
      (rc.n ≠ 0 → ∃ y : ValsB false B N, HEq Pv y ∧ ValsB.gather N ix rc.val = .ok y) ∧
      (rc.n ≠ 0 → kscan .sub false .i64 .i64 N none [(N, bp), (N, nc)] [] [] = .ok (s1, f1)) ∧
      (rc.n ≠ 0 → kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 0 = .ok w0) ∧
      (rc.n ≠ 0 → kscan .max false .i64 .i64 N none [(N, s1), (N, w0)] [] [] = .ok (ix, f2)) := by
    by_cases h0 : rc.n = 0
    · exact ⟨.pos, .pos, none, .pos, none, absurd h0, absurd h0, absurd h0, absurd h0⟩
    obtain ⟨-, ix, y, hix, hy, hPv⟩ := hP h0
    obtain ⟨s1, f1, w0, f2, hsub, hw0, hmx⟩ := lamIx_kernels hkc hix
    exact ⟨ix, s1, f1, w0, f2, fun _ => ⟨y, hPv, hy⟩, fun _ => hsub, fun _ => hw0, fun _ => hmx⟩
  obtain ⟨md, pk, hzk⟩ := colConst_ok kc.toUSize 0
  have hcm' := (colMap_closed (op := .first) (by lockstep) hcm).2.2
  have hmc' : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) kc.toUSize pn.toUInt64 = .ok mc.enc := by
    rw [← Rel.colConst_eq]; exact constArr_ok hmc
  obtain ⟨rr, hrr⟩ := hmax bg (kseen_g hks).1 (kseen_g hks).2
  have hknk : ∃ o, colMap .lt kc.toUSize (.foR md pk) cD = .ok o :=
    colMap_ok (op := .lt) (t := .i64) rfl (by rw [colConst_raw hzk]; simp) (Rel.Verify.kscatter_closed hsca).2.1
      (colConst_plain hzk).2 (Rel.Verify.kscatter_plain hsca hcm') (fun i hi c => ⟨_, rfl⟩)
  refine lamB_builds hcat h63 (pn := pn) (Pv := Pv) (zR := zR) (pe := bp) hX hRk hRv
    hzR (fun es vs p k g f _ _ hks' => hmaxR g (kseen_g hks').1 (kseen_g hks').2)
    (colArr_ok hlo0) (colMap_kscan (colArr_ok hlo)) hw hsc (colArr_ok hhi0) (colMap_kscan (colArr_ok hhi)) hzk hknk he
    hwh (posMask_agree he hwh) hg1 hg2 hgD hglo hghi
    (canOK_total _) hcT hn hx hR hrc (canOK_total _) hcat' hlt hconc hbs hka hks hz hrr hkc hkn hcm hsca
    (fun h => (hZ h).1) (fun h => (hZ h).2) (fun h => (hP h).1) hPvP hmc' hsub hw0 hmx hfo hkk

/-- **`unconsB` (`left`) builds `Tab.uncons`**: `funV1_builds` over the one array column `cs` (registers `X`), then
    `sumBoundB`, the mask `mapB .lt` and its `whereB`, the gathers, `canonT` (`canonT_builds`). The kernel facts hold of
    every `X`: `ltMask_agree` (`whereB`'s chain), `constOp_total` (the new lower bounds), `canOK_total`. -/
theorem unconsB_builds {B : Obj} {nv : USize} {X : Vals (.arr B) nv} {u : Tab (.arr B) (.prod B (.arr B))} {cs : Cols}
    {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hu : Tab.uncons X = .ok u) (hcs : ColsOf (.arr B) cs)
    (hn : rs[n]? = some (.size nv)) (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr B) U.key → ColsOf (.prod B (.arr B)) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (unconsB B true n cs >>= kk) rs out := by
  obtain ⟨m, lo, hi, f⟩ := X
  have hmem := hu
  simp only [Tab.uncons] at hu
  split at hu; · cases hu
  rename_i hb
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hu
  split at hu; · cases hu
  rename_i lt hlt
  split at hu; · cases hu
  rename_i ex hwh
  obtain ⟨M, sel⟩ := ex
  dsimp only at hu
  split at hu; · cases hu
  rename_i sM hsM
  split at hu; · cases hu
  rename_i gX hgX
  split at hu; · cases hu
  rename_i gf hgf
  split at hu; · cases hu
  rename_i l hl
  split at hu; · cases hu
  rename_i eM heM
  have hmemP : Tab.uncons ⟨m, (lo, hi, f)⟩ = Tab.canon ⟨M, gX, (gf, ⟨m, (l, eM, f)⟩)⟩ := by
    simp only [Tab.uncons, if_neg hb, Bind.bind, Except.bind, Pure.pure, Except.pure, hlt, hwh, hsM, hgX, hgf, hl, heM]
  obtain ⟨hn1, hm1, hs1⟩ := sumBound_facts h63 hb
  obtain ⟨z, hz, hsc⟩ := canOK_total _
  have hRc : Tab.canon ⟨M, gX, (gf, ⟨m, (l, eM, f)⟩)⟩ = .ok u := hu
  obtain ⟨fk, hfk⟩ := colMap_kscan hlt
  obtain ⟨zc2, pc, ixc, ix1c, zrc, onec, cutc, fo, ixf, cutf, f1, hz2, hp2, hf2, hK2, hix2, hs2, hzr, hone2, hcut, hg2,
    hrt⟩ := ltMask_agree lo hi hlt hwh
  obtain ⟨k1, o1, hk1, ho1⟩ := constOp_total (op := .add) (fun c b => ⟨_, rfl⟩) (by decide) (by decide) sM 1
  obtain ⟨fa, hfa⟩ := colMap_kscan ho1
  obtain rfl : o1 = l.enc := colMap_const_eq hk1 ho1 (colArr_ok hl) (fun w v h => by
    simp only [Op.eval, Except.ok.injEq] at h ⊢; rw [← h, UInt64.add_comm])
  obtain ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ := id hcs
  have key : ∀ cs', Cols.shape cs' = Cols.shape [Col.arr p mR loR hiR fcs] →
      ∃ p' m' lo' hi' f', cs' = [.arr p' m' lo' hi' f'] ∧ ColsOf B f' := fun cs' hs => by
    obtain ⟨p', m', lo', hi', f', h, hf'⟩ := ColsOf.shape (.arr B) ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ hs
    exact ⟨p', m', lo', hi', f', h, hf'⟩
  unfold unconsB
  simp only [if_true]
  refine funV1_builds (P := fun U => ColsOf (.arr B) U.key ∧ ColsOf (.prod B (.arr B)) U.val)
    (o := (Val.size u.n :: (u.key.regVals ++ u.val.regVals)).toArray) hx hn hfo ?_ ?_ ?_ ?_ ?_ ?_
  · intro n X Ts
    refine Grows.bind (?_ : Grows I (arrCol "uncons" X)) fun a => ?_
    · unfold arrCol; split
      · exact Grows.pure _
      · exact Grows.throw _
    · obtain ⟨m, lo, hi, f⟩ := a
      dsimp only
      refine (Grows.sumBoundB _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.whereB _ _).bind fun ⟨M, sel⟩ => (Grows.gatherCols _ _ _ _).bind fun _ =>
        (Grows.gatherB _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
        (Grows.repath _ _ _).bind fun _ => (Grows.wordsB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.gatherB _ _ _ _).bind fun _ => (Grows.repath _ _ _).bind fun _ => Grows.canonT _
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk u.key
    have h2 := ColsOf.regs_length hv u.val
    simp [TabB.regs, Cols.regs_append] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' hs hr
    obtain ⟨p', m', lo', hi', f', rfl, hf'⟩ := key cs' hs
    have hge : AllGe rs.size (Cols.regs [Col.arr p' m' lo' hi' f']) := fun a h => by
      rw [hr, List.mem_range'_1] at h; omega
    have gm : rs.size ≤ m' := hge _ (by simp [Cols.regs, Col.regs])
    have glo : rs.size ≤ lo' := hge _ (by simp [Cols.regs, Col.regs])
    have ghi : rs.size ≤ hi' := hge _ (by simp [Cols.regs, Col.regs])
    have gf : AllGe rs.size (Cols.regs f') := fun a h => hge a (by simp [Cols.regs, Col.regs, h])
    simp only [arrCol, pure_bind]
    refine (Typed.sumBoundB (Nat.le_refl _) gm).bind fun _ _ => ?_
    refine (Typed.mapB (Nat.le_refl _) glo ghi).bind fun mk hmk => ?_
    refine (Typed.whereB (Nat.le_refl _) hmk).bind fun ⟨M, sel⟩ ⟨hM, hsel⟩ => ?_
    dsimp only
    refine (Typed.gatherCols hM _ _ (Nat.le_refl _) hge).bind fun kc hkc => ?_
    refine Typed.gatherB.bind fun sr hsr => ?_
    refine (Typed.gatherCols hM _ _ gm gf).bind fun cg hcg => ?_
    refine (Typed.repath _ _ _ hcg).bind fun r1 hr1 => ?_
    refine Typed.wordsB.bind fun w hw => (Typed.mapB hM hsr hw).bind fun lr hlr => Typed.gatherB.bind fun er her => ?_
    refine (Typed.repath _ _ _ gf).bind fun r2 hr2 => ?_
    refine (Typed.canonT _ (fun a h => ?_)).mono fun _ _ => trivial
    simp only [TabB.regs, Cols.regs_append, Cols.regs, Col.regs, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | h | h | (rfl | rfl | rfl) | h
    · exact hM
    · exact hkc a h
    · exact hr1 a h
    · exact gm
    · exact hlr
    · exact her
    · exact hr2 a h
  · intro cs' hs hr
    obtain ⟨p', m', lo', hi', f', rfl, hf'⟩ := key cs' hs
    have hX' : ColsOf (.arr B) [Col.arr p' m' lo' hi' f'] := ⟨p', m', lo', hi', f', rfl, hf'⟩
    have hlx := ColsOf.regs_length (A := .arr B) hcs (o := false) (n := nv) ⟨m, (lo, hi, f)⟩
    let pv : Array Val := (Val.size nv :: ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩).toArray
    have hn' : (rs ++ pv)[rs.size]? = some (.size nv) := by simp [pv]
    have hxr : (Cols.regs [Col.arr p' m' lo' hi' f']).mapM (fun i => (rs ++ pv)[i]?) =
        some (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩) := by
      have := mapM_range_append (rs.push (.size nv)) (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩)
      rwa [Array.size_push, ← hlx, ← hr, show rs.push (Val.size nv) ++
        (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩).toArray = rs ++ pv by simp [pv]] at this
    have hxc : (m' :: lo' :: hi' :: Cols.regs f').mapM (fun i => (rs ++ pv)[i]?) =
        some (Val.size m :: Reg.put lo.enc :: Reg.put hi.enc :: ValsB.regVals f) := by
      simpa [Cols.regs, Col.regs, ValsB.regVals] using hxr
    obtain ⟨ha, hr1⟩ := mapM_get_cons hxc
    obtain ⟨hlo0, hr2⟩ := mapM_get_cons hr1
    obtain ⟨hhi0, hfx⟩ := mapM_get_cons hr2
    simp only [arrCol, pure_bind, bind_assoc]
    have key2 : ∀ Y : Unit → Bld (Array Nat), (sumBoundB "uncons" rs.size m' >>= Y) =
        ((sumBoundB "uncons" rs.size m' >>= fun _ => Pure.pure (#[] : Array Nat)) >>= fun _ => Y ()) := fun Y => by simp
    rw [key2]
    refine Builds.bindF (Free.bind (Free.sumBoundB _ _ _) fun _ => Free.pure _)
      (sumBoundB_builds (out := (#[] : Array Val)) hn' ha hn1 hm1 hs1 fun R _ => Builds.pure fun who => by simp; rfl)
      fun r xs hr0 => ?_
    have hE0 : Extends (rs ++ pv) (rs ++ pv ++ xs) := fun h => get_app h
    up hE0 [hn' ha hlo0 hhi0]
    have hx0 := mapM_extends hE0 hxr
    have hfx0 := mapM_extends hE0 hfx
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn' hlo0 (enc_get_put _) hhi0 (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfk) fun mk R1 hmk hE1 => ?_
    up hE1 [hn' ha hlo0 hhi0]
    replace hx0 := mapM_extends hE1 hx0
    replace hfx0 := mapM_extends hE1 hfx0
    refine Builds.bind2F (Free.whereB _ _) (whereB_builds hn' (by simp [hmk, enc_get_put]) hz2 hp2 hf2 hK2 hix2 hs2
      hzr hone2 hcut hg2 hrt) fun kr sr R9 hk9 hsr9 hE9 => ?_
    up hE9 [hn' ha hlo0 hhi0]
    replace hx0 := mapM_extends hE9 hx0
    replace hfx0 := mapM_extends hE9 hfx0
    refine gatherCols_builds (.arr B) hX' hx0 hk9 hsr9 hn' hgX hfo ?_
    intro fg2 kc ys he hf ho hsh hreg
    have hE2 : Extends R9 (R9 ++ ys) := fun h => get_app h
    up hE2 [hn' ha hlo0 hhi0 hk9 hsr9]
    replace hfx0 := mapM_extends hE2 hfx0
    refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hk9 hsr9 hn' hlo0 (ColB.gather_kgather hsM))
      fun sr' R2 hsMr hE3 => ?_
    up hE3 [hn' ha hlo0 hhi0 hk9 hsr9]
    replace hfx0 := mapM_extends hE3 hfx0
    have hreg' := mapM_extends hE3 hreg
    refine gatherCols_builds B hf' hfx0 hk9 hsMr ha hgf ho ?_
    intro fg3 cg ys3 he3 hf3 ho3 hsh3 hreg3
    have hE4 : Extends R2 (R2 ++ ys3) := fun h => get_app h
    up hE4 [hn' ha hlo0 hhi0 hk9 hsr9 hsMr]
    have hreg'' := mapM_extends hE4 hreg'
    obtain ⟨cs5, hrp, hc5, hr5⟩ := repath_eq B (pre := ".1") (ColsOf.shape B hf' hsh3)
    rw [hrp, pure_bind]
    refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds (c := k1) hk9 (by rw [← Rel.colConst_eq]; exact hk1))
      fun wr R3 hwr hE5 => ?_
    up hE5 [hn' ha hlo0 hhi0 hk9 hsr9 hsMr]
    have hreg3' := mapM_extends hE5 hreg3
    have hreg''' := mapM_extends hE5 hreg''
    have hfx1 := mapM_extends hE5 (mapM_extends hE4 hfx0)
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hk9 hsMr (enc_get_put _) hwr (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfa) fun lr R4 hlr hE6 => ?_
    up hE6 [hn' ha hlo0 hhi0 hk9 hsr9 hsMr]
    have hreg4 := mapM_extends hE6 hreg'''
    have hreg34 := mapM_extends hE6 hreg3'
    have hfx2 := mapM_extends hE6 hfx1
    refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hk9 hsr9 hn' hhi0 (ColB.gather_kgather heM))
      fun er R5 her hE7 => ?_
    up hE7 [hn' ha hlo0 hhi0 hk9 hsr9 hsMr hlr]
    have hreg5 := mapM_extends hE7 hreg4
    have hreg35 := mapM_extends hE7 hreg34
    have hfx3 := mapM_extends hE7 hfx2
    obtain ⟨cs6, hrp2, hc6, hr6⟩ := repath_eq B (pre := ".2.e") hf'
    rw [hrp2, pure_bind]
    have hk' : ColsOf (.arr B) kc := ColsOf.shape _ hX' hsh
    have hvT : ColsOf (.prod B (.arr B)) (cs5 ++ [Col.arr ".2" m' lr er cs6]) :=
      ⟨cs5, [Col.arr ".2" m' lr er cs6], rfl, hc5, ".2", m', lr, er, cs6, rfl, hc6⟩
    refine canonT_builds (R := ⟨M, gX, (gf, ⟨m, (l, eM, f)⟩)⟩) (R' := u) (T := ⟨kr, kc, cs5 ++ [Col.arr ".2" m' lr er cs6]⟩)
      h63 hk' hvT ?_ hRc hz hsc ho3 ?_
    · simp only [TabB.regs, Cols.regs_append]
      have hv : (Cols.regs (cs5 ++ [Col.arr ".2" m' lr er cs6])).mapM (fun i => R5[i]?) =
          some (gf.regVals ++ ValsB.regVals (A := .arr B) (n := M) (o := false) ⟨m, (l, eM, f)⟩) := by
        rw [Cols.regs_append, List.mapM_append, hr5, hreg35]
        simp [Cols.regs, Col.regs, hr6, ha, hlr, her, hfx3, ValsB.regVals]
        rfl
      refine omapM_cons.mpr ⟨_, _, hk9, ?_, rfl⟩
      rw [List.mapM_append, hreg5, ← Cols.regs_append, hv]
      rfl
    · intro fg5 U ys5 he5 hf5 hfo5 hs1 hs2 hrU
      refine ⟨fg5, Builds.answerRegs ⟨ColsOf.shape _ hk' hs1, ColsOf.shape _ hvT hs2⟩ (tabsRegs_eq _) fun _ =>
        reads_of (by simpa using hrU)⟩
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by unfold TabHolds tabVals; simpa using hr)

/-- **`peelB` (`left`) builds `Tab.peelL`**: `unconsB`, `compB`
    (`compWithB_builds`), then two `projT`s (`projT_left_builds`, `projT_right_builds`). Premises at the concrete tables:
    `hcm1 hcm2 hcm3` (the three `Tab.comp`s, bridged by `compWith_eq_from`), `hz1 hsc1 hz2 hsc2` (the `piB` kernel facts). -/
theorem peelB_left_builds {K E : Obj} {rest rest' : Tab K (.arr E)} {u : Tab (.arr E) (.prod E (.arr E))}
    {c : Tab K (.prod E (.arr E))} {So : Tab (.prod E (.arr E)) E} {Sr : Tab (.prod E (.arr E)) (.arr E)}
    {el : Tab K E} {R : TabB} {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB × TabB → Bld (Array Nat)}
    {out : Array Val} {z1 z2 : Enc} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hRk : ColsOf K R.key)
    (hRv : ColsOf (.arr E) R.val) (hR : TabHolds R rest rs) (hrW : rest.WF) (hu : Tab.uncons rest.val = .ok u)
    (hcm1 : rest.comp u = .ok c)
    (hSo : Tab.outl c.val = .ok So) (hSr : Tab.outr c.val = .ok Sr)
    (hz1 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) c.n 0 = .ok z1)
    (hsc1 : ∀ es vs p k g f, ValsB.cols (A := .prod (.prod E (.arr E)) E) (c.val, c.val.1) = .ok es →
      kasc c.n es = .ok (vs, p) → kseen c.n ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 c.n (some z1) [(c.n, z1), (c.n, g)] [] [] = .ok r)
    (hz2 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) c.n 0 = .ok z2)
    (hsc2 : ∀ es vs p k g f, ValsB.cols (A := .prod (.prod E (.arr E)) (.arr E)) (c.val, c.val.2) = .ok es →
      kasc c.n es = .ok (vs, p) → kseen c.n ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 c.n (some z2) [(c.n, z2), (c.n, g)] [] [] = .ok r)
    (hcm2 : c.comp So = .ok el)
    (hcm3 : c.comp Sr = .ok rest') (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (P : TabB × TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf K P.1.key → ColsOf E P.1.val → ColsOf K P.2.key →
      ColsOf (.arr E) P.2.val → TabHolds P.1 el (rs ++ ys) → TabHolds P.2 rest' (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk P) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (peelB E true R >>= kk) rs out := by
  have huW := Tab.uncons_wf hu hrW.2
  have hbr1 := Tab.compWith_eq_from (bound := Tab.blockRows) hcm1 hrW huW
  obtain ⟨x, hx, hf1⟩ := except_bind_ok hbr1
  have hcW : c.WF := Tab.compFrom_wf hf1 hrW huW
  have hbr2 := Tab.compWith_eq_from (bound := Tab.blockRows) hcm2 hcW (Tab.outl_wf hSo hcW.2)
  have hbr3 := Tab.compWith_eq_from (bound := Tab.blockRows) hcm3 hcW (Tab.outr_wf hSr hcW.2)
  unfold peelB
  simp only [if_true, bind_assoc, pure_bind]
  obtain ⟨hn, -, hx⟩ := TabHolds.parts hRk hR
  refine unconsB_builds h63 hu hRv hn hx hfo ?_
  intro fg2 U ys he hf ho hUk hUv hU
  refine compWithB_builds hc h63 K (.arr E) (.prod E (.arr E)) (bound := Tab.blockRows) (packT_tabSpecWF h63) hrW
    (Tab.uncons_wf hu hrW.2) hRk hRv hUk hUv (mapM_extends (fun h => get_app h) hR) hU hbr1 ho ?_
  intro fg3 C ys3 he3 hf3 ho3 hCk hCv hC
  have hCk' := ColsOf.shape _ hRk hCk
  have hCv' := ColsOf.shape _ hUv hCv
  refine projT_left_builds hc h63 hCk' hCv' hC hcW hSo hz1 hsc1 hbr2 ho3 ?_
  intro fg4 El ys4 he4 hf4 ho4 hEk hEv hEl
  refine projT_right_builds hc h63 hCk' hCv' (mapM_extends (fun h => get_app h) hC) hcW hSr hz2 hsc2 hbr3 ho4 ?_
  intro fg5 Re ys5 he5 hf5 ho5 hRek hRev hRe
  have := hkk fg5 (El, Re) (ys ++ ys3 ++ ys4 ++ ys5) (FExt.trans he (FExt.trans he3 (FExt.trans he4 he5)))
    (hf.trans (hf3.trans (hf4.trans hf5))) ho5 hEk hEv hRek hRev
    (by simpa [Array.append_assoc] using mapM_extends (fun h => get_app h) hEl)
    (by simpa [Array.append_assoc] using hRe)
  simpa [Array.append_assoc] using this

/-- **`unconsB` (`right`) builds `Tab.unsnoc`**: as `unconsB_builds`, the upper bounds gathered, `mapB .sub` of them and
    `1` the new upper bounds `l`; `hsub` is `hadd`'s mirror, `hcan` and `hW` unchanged in kind. -/
theorem unsnocB_builds {B : Obj} {nv : USize} {X : Vals (.arr B) nv} {u : Tab (.arr B) (.prod (.arr B) B)} {cs : Cols}
    {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hu : Tab.unsnoc X = .ok u) (hcs : ColsOf (.arr B) cs)
    (hn : rs[n]? = some (.size nv)) (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.arr B) U.key → ColsOf (.prod (.arr B) B) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (unconsB B false n cs >>= kk) rs out := by
  obtain ⟨m, lo, hi, f⟩ := X
  have hmem := hu
  simp only [Tab.unsnoc] at hu
  split at hu; · cases hu
  rename_i hb
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hu
  split at hu; · cases hu
  rename_i lt hlt
  split at hu; · cases hu
  rename_i ex hwh
  obtain ⟨M, sel⟩ := ex
  dsimp only at hu
  split at hu; · cases hu
  rename_i hM hhM
  split at hu; · cases hu
  rename_i l hl
  split at hu; · cases hu
  rename_i gX hgX
  split at hu; · cases hu
  rename_i sL hsL
  split at hu; · cases hu
  rename_i gf hgf
  have hmemP : Tab.unsnoc ⟨m, (lo, hi, f)⟩ = Tab.canon ⟨M, gX, (⟨m, (sL, l, f)⟩, gf)⟩ := by
    simp only [Tab.unsnoc, if_neg hb, Bind.bind, Except.bind, Pure.pure, Except.pure, hlt, hwh, hhM, hl, hgX, hsL, hgf]
  obtain ⟨hn1, hm1, hs1⟩ := sumBound_facts h63 hb
  obtain ⟨z, hz, hsc⟩ := canOK_total _
  have hRc : Tab.canon ⟨M, gX, (⟨m, (sL, l, f)⟩, gf)⟩ = .ok u := hu
  obtain ⟨fk, hfk⟩ := colMap_kscan hlt
  obtain ⟨zc2, pc, ixc, ix1c, zrc, onec, cutc, fo, ixf, cutf, f1, hz2, hp2, hf2, hK2, hix2, hs2, hzr, hone2, hcut, hg2,
    hrt⟩ := ltMask_agree lo hi hlt hwh
  obtain ⟨k1, o1, hk1, ho1⟩ := constOp_total (op := .sub) (fun c b => ⟨_, rfl⟩) (by decide) (by decide) hM 1
  obtain ⟨fa, hfa⟩ := colMap_kscan ho1
  obtain rfl : o1 = l.enc := colMap_const_eq hk1 ho1 (colArr_ok hl) (fun w v h => by
    simp only [Op.eval, Except.ok.injEq] at h ⊢; rw [← h, UInt64.add_comm, UInt64.sub_eq_add_neg]; congr 1)
  obtain ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ := id hcs
  have key : ∀ cs', Cols.shape cs' = Cols.shape [Col.arr p mR loR hiR fcs] →
      ∃ p' m' lo' hi' f', cs' = [.arr p' m' lo' hi' f'] ∧ ColsOf B f' := fun cs' hs => by
    obtain ⟨p', m', lo', hi', f', h, hf'⟩ := ColsOf.shape (.arr B) ⟨p, mR, loR, hiR, fcs, rfl, hfc⟩ hs
    exact ⟨p', m', lo', hi', f', h, hf'⟩
  unfold unconsB
  simp only [Bool.false_eq_true, if_false]
  refine funV1_builds (P := fun U => ColsOf (.arr B) U.key ∧ ColsOf (.prod (.arr B) B) U.val)
    (o := (Val.size u.n :: (u.key.regVals ++ u.val.regVals)).toArray) hx hn hfo ?_ ?_ ?_ ?_ ?_ ?_
  · intro n X Ts
    refine Grows.bind (?_ : Grows I (arrCol "unsnoc" X)) fun a => ?_
    · unfold arrCol; split
      · exact Grows.pure _
      · exact Grows.throw _
    · obtain ⟨m, lo, hi, f⟩ := a
      dsimp only
      refine (Grows.sumBoundB _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.whereB _ _).bind fun ⟨M, sel⟩ => (Grows.gatherCols _ _ _ _).bind fun _ =>
        (Grows.gatherB _ _ _ _).bind fun _ => (Grows.wordsB _ _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ =>
        (Grows.repath _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun _ =>
        (Grows.repath _ _ _).bind fun _ => Grows.canonT _
  · rintro U ⟨hk, hv⟩
    have h1 := ColsOf.regs_length hk u.key
    have h2 := ColsOf.regs_length hv u.val
    simp [TabB.regs, Cols.regs_append] <;> omega
  · rintro U V hk hv ⟨h1, h2⟩
    exact ⟨ColsOf.shape _ h1 hk, ColsOf.shape _ h2 hv⟩
  · intro cs' hs hr
    obtain ⟨p', m', lo', hi', f', rfl, hf'⟩ := key cs' hs
    have hge : AllGe rs.size (Cols.regs [Col.arr p' m' lo' hi' f']) := fun a h => by
      rw [hr, List.mem_range'_1] at h; omega
    have gm : rs.size ≤ m' := hge _ (by simp [Cols.regs, Col.regs])
    have glo : rs.size ≤ lo' := hge _ (by simp [Cols.regs, Col.regs])
    have ghi : rs.size ≤ hi' := hge _ (by simp [Cols.regs, Col.regs])
    have gf : AllGe rs.size (Cols.regs f') := fun a h => hge a (by simp [Cols.regs, Col.regs, h])
    simp only [arrCol, pure_bind]
    refine (Typed.sumBoundB (Nat.le_refl _) gm).bind fun _ _ => ?_
    refine (Typed.mapB (Nat.le_refl _) glo ghi).bind fun mk hmk => ?_
    refine (Typed.whereB (Nat.le_refl _) hmk).bind fun ⟨M, sel⟩ ⟨hM, hsel⟩ => ?_
    dsimp only
    refine (Typed.gatherCols hM _ _ (Nat.le_refl _) hge).bind fun kc hkc => ?_
    refine Typed.gatherB.bind fun hr' hhr => ?_
    refine Typed.wordsB.bind fun w hw => (Typed.mapB hM hhr hw).bind fun lr hlr => Typed.gatherB.bind fun sr hsr => ?_
    refine (Typed.repath _ _ _ gf).bind fun r1 hr1 => ?_
    refine (Typed.gatherCols hM _ _ gm gf).bind fun cg hcg => ?_
    refine (Typed.repath _ _ _ hcg).bind fun r2 hr2 => ?_
    refine (Typed.canonT _ (fun a h => ?_)).mono fun _ _ => trivial
    simp only [TabB.regs, Cols.regs_append, Cols.regs, Col.regs, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | h | ((rfl | rfl | rfl) | h) | h
    · exact hM
    · exact hkc a h
    · exact gm
    · exact hsr
    · exact hlr
    · exact hr1 a h
    · exact hr2 a h
  · intro cs' hs hr
    obtain ⟨p', m', lo', hi', f', rfl, hf'⟩ := key cs' hs
    have hX' : ColsOf (.arr B) [Col.arr p' m' lo' hi' f'] := ⟨p', m', lo', hi', f', rfl, hf'⟩
    have hlx := ColsOf.regs_length (A := .arr B) hcs (o := false) (n := nv) ⟨m, (lo, hi, f)⟩
    let pv : Array Val := (Val.size nv :: ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩).toArray
    have hn' : (rs ++ pv)[rs.size]? = some (.size nv) := by simp [pv]
    have hxr : (Cols.regs [Col.arr p' m' lo' hi' f']).mapM (fun i => (rs ++ pv)[i]?) =
        some (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩) := by
      have := mapM_range_append (rs.push (.size nv)) (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩)
      rwa [Array.size_push, ← hlx, ← hr, show rs.push (Val.size nv) ++
        (ValsB.regVals (o := false) (A := .arr B) (n := nv) ⟨m, (lo, hi, f)⟩).toArray = rs ++ pv by simp [pv]] at this
    have hxc : (m' :: lo' :: hi' :: Cols.regs f').mapM (fun i => (rs ++ pv)[i]?) =
        some (Val.size m :: Reg.put lo.enc :: Reg.put hi.enc :: ValsB.regVals f) := by
      simpa [Cols.regs, Col.regs, ValsB.regVals] using hxr
    obtain ⟨ha, hr1⟩ := mapM_get_cons hxc
    obtain ⟨hlo0, hr2⟩ := mapM_get_cons hr1
    obtain ⟨hhi0, hfx⟩ := mapM_get_cons hr2
    simp only [arrCol, pure_bind, bind_assoc]
    have key2 : ∀ Y : Unit → Bld (Array Nat), (sumBoundB "unsnoc" rs.size m' >>= Y) =
        ((sumBoundB "unsnoc" rs.size m' >>= fun _ => Pure.pure (#[] : Array Nat)) >>= fun _ => Y ()) := fun Y => by simp
    rw [key2]
    refine Builds.bindF (Free.bind (Free.sumBoundB _ _ _) fun _ => Free.pure _)
      (sumBoundB_builds (out := (#[] : Array Val)) hn' ha hn1 hm1 hs1 fun R _ => Builds.pure fun who => by simp; rfl)
      fun r xs hr0 => ?_
    have hE0 : Extends (rs ++ pv) (rs ++ pv ++ xs) := fun h => get_app h
    up hE0 [hn' ha hlo0 hhi0]
    have hx0 := mapM_extends hE0 hxr
    have hfx0 := mapM_extends hE0 hfx
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn' hlo0 (enc_get_put _) hhi0 (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfk) fun mk R1 hmk hE1 => ?_
    up hE1 [hn' ha hlo0 hhi0]
    replace hx0 := mapM_extends hE1 hx0
    replace hfx0 := mapM_extends hE1 hfx0
    refine Builds.bind2F (Free.whereB _ _) (whereB_builds hn' (by simp [hmk, enc_get_put]) hz2 hp2 hf2 hK2 hix2 hs2
      hzr hone2 hcut hg2 hrt) fun kr sr R9 hk9 hsr9 hE9 => ?_
    up hE9 [hn' ha hlo0 hhi0]
    replace hx0 := mapM_extends hE9 hx0
    replace hfx0 := mapM_extends hE9 hfx0
    refine gatherCols_builds (.arr B) hX' hx0 hk9 hsr9 hn' hgX hfo ?_
    intro fg2 kc ys he hf ho hsh hreg
    have hE2 : Extends R9 (R9 ++ ys) := fun h => get_app h
    up hE2 [hn' ha hlo0 hhi0 hk9 hsr9]
    replace hfx0 := mapM_extends hE2 hfx0
    refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hk9 hsr9 hn' hhi0 (ColB.gather_kgather hhM))
      fun hr' R2 hhMr hE3 => ?_
    up hE3 [hn' ha hlo0 hhi0 hk9 hsr9]
    replace hfx0 := mapM_extends hE3 hfx0
    have hreg' := mapM_extends hE3 hreg
    refine Builds.bind1F (Free.wordsB _ _) (wordsB_builds (c := k1) hk9 (by rw [← Rel.colConst_eq]; exact hk1))
      fun wr R3 hwr hE5 => ?_
    up hE5 [hn' ha hlo0 hhi0 hk9 hsr9 hhMr]
    have hreg'' := mapM_extends hE5 hreg'
    have hfx1 := mapM_extends hE5 hfx0
    refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hk9 hhMr (enc_get_put _) hwr (enc_get_put _)
      (by rop) (qtype_get_put _) (qtype_get_put _) (by rop) (by rop) hfa) fun lr R4 hlr hE6 => ?_
    up hE6 [hn' ha hlo0 hhi0 hk9 hsr9 hhMr]
    have hreg''' := mapM_extends hE6 hreg''
    have hfx2 := mapM_extends hE6 hfx1
    refine Builds.bind1F (Free.gatherB _ _ _ _) (gatherB_builds1 hk9 hsr9 hn' hlo0 (ColB.gather_kgather hsL))
      fun slr R5 hslr hE7 => ?_
    up hE7 [hn' ha hlo0 hhi0 hk9 hsr9 hhMr hlr]
    have hreg4 := mapM_extends hE7 hreg'''
    have hfx3 := mapM_extends hE7 hfx2
    obtain ⟨csA, hrpA, hcA, hrA⟩ := repath_eq B (pre := ".1.e") hf'
    rw [hrpA, pure_bind]
    have hreg5 := mapM_extends hE7 hreg'''
    refine gatherCols_builds B hf' hfx3 hk9 hlr ha hgf ho ?_
    intro fg3 cg ys3 he3 hf3 ho3 hsh3 hreg3
    have hE4 : Extends R5 (R5 ++ ys3) := fun h => get_app h
    up hE4 [hn' ha hlo0 hhi0 hk9 hsr9 hhMr hlr hslr]
    have hreg6 := mapM_extends hE4 hreg5
    have hfx4 := mapM_extends hE4 hfx3
    obtain ⟨csB, hrpB, hcB, hrB⟩ := repath_eq B (pre := ".2") (ColsOf.shape B hf' hsh3)
    rw [hrpB, pure_bind]
    have hk' : ColsOf (.arr B) kc := ColsOf.shape _ hX' hsh
    have hvT : ColsOf (.prod (.arr B) B) ([Col.arr ".1" m' slr lr csA] ++ csB) :=
      ⟨[Col.arr ".1" m' slr lr csA], csB, rfl, ⟨".1", m', slr, lr, csA, rfl, hcA⟩, hcB⟩
    refine canonT_builds (R := ⟨M, gX, (⟨m, (sL, l, f)⟩, gf)⟩) (R' := u)
      (T := ⟨kr, kc, [Col.arr ".1" m' slr lr csA] ++ csB⟩) h63 hk' hvT ?_ hRc hz hsc ho3 ?_
    · simp only [TabB.regs, Cols.regs_append]
      have hv : (Cols.regs ([Col.arr ".1" m' slr lr csA] ++ csB)).mapM (fun i => (R5 ++ ys3)[i]?) =
          some (ValsB.regVals (A := .arr B) (n := M) (o := false) ⟨m, (sL, l, f)⟩ ++ gf.regVals) := by
        rw [Cols.regs_append, List.mapM_append, hrB, hreg3]
        simp [Cols.regs, Col.regs, hrA, ha, hlr, hslr, hfx4, ValsB.regVals]
        rfl
      refine omapM_cons.mpr ⟨_, _, hk9, ?_, rfl⟩
      rw [List.mapM_append, hreg6, ← Cols.regs_append, hv]
      rfl
    · intro fg5 U ys5 he5 hf5 hfo5 hs1 hs2 hrU
      refine ⟨fg5, Builds.answerRegs ⟨ColsOf.shape _ hk' hs1, ColsOf.shape _ hvT hs2⟩ (tabsRegs_eq _) fun _ =>
        reads_of (by simpa using hrU)⟩
  · intro fg2 V ys he hf ho ⟨hk, hv⟩ hr
    exact hkk fg2 V ys he hf ho hk hv (by unfold TabHolds tabVals; simpa using hr)

/-- **`peelB` (`right`) builds `Tab.peelR`**: the mirror of `peelB_left_builds`, `unsnocB_builds` first and the elements
    `c ≫ π₂` read before the rest `c ≫ π₁`. -/
theorem peelB_right_builds {K E : Obj} {rest rest' : Tab K (.arr E)} {u : Tab (.arr E) (.prod (.arr E) E)}
    {c : Tab K (.prod (.arr E) E)} {So : Tab (.prod (.arr E) E) E} {Sr : Tab (.prod (.arr E) E) (.arr E)}
    {el : Tab K E} {R : TabB} {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB × TabB → Bld (Array Nat)}
    {out : Array Val} {z1 z2 : Enc} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hRk : ColsOf K R.key)
    (hRv : ColsOf (.arr E) R.val) (hR : TabHolds R rest rs) (hrW : rest.WF) (hu : Tab.unsnoc rest.val = .ok u)
    (hcm1 : rest.comp u = .ok c)
    (hSo : Tab.outr c.val = .ok So) (hSr : Tab.outl c.val = .ok Sr)
    (hz1 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) c.n 0 = .ok z1)
    (hsc1 : ∀ es vs p k g f, ValsB.cols (A := .prod (.prod (.arr E) E) E) (c.val, c.val.2) = .ok es →
      kasc c.n es = .ok (vs, p) → kseen c.n ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 c.n (some z1) [(c.n, z1), (c.n, g)] [] [] = .ok r)
    (hz2 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) c.n 0 = .ok z2)
    (hsc2 : ∀ es vs p k g f, ValsB.cols (A := .prod (.prod (.arr E) E) (.arr E)) (c.val, c.val.1) = .ok es →
      kasc c.n es = .ok (vs, p) → kseen c.n ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 c.n (some z2) [(c.n, z2), (c.n, g)] [] [] = .ok r)
    (hcm2 : c.comp So = .ok el)
    (hcm3 : c.comp Sr = .ok rest') (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (P : TabB × TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf K P.1.key → ColsOf E P.1.val → ColsOf K P.2.key →
      ColsOf (.arr E) P.2.val → TabHolds P.1 el (rs ++ ys) → TabHolds P.2 rest' (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk P) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (peelB E false R >>= kk) rs out := by
  have huW := Tab.unsnoc_wf hu hrW.2
  have hbr1 := Tab.compWith_eq_from (bound := Tab.blockRows) hcm1 hrW huW
  obtain ⟨x, hx, hf1⟩ := except_bind_ok hbr1
  have hcW : c.WF := Tab.compFrom_wf hf1 hrW huW
  have hbr2 := Tab.compWith_eq_from (bound := Tab.blockRows) hcm2 hcW (Tab.outr_wf hSo hcW.2)
  have hbr3 := Tab.compWith_eq_from (bound := Tab.blockRows) hcm3 hcW (Tab.outl_wf hSr hcW.2)
  unfold peelB
  simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  obtain ⟨hn, -, hx⟩ := TabHolds.parts hRk hR
  refine unsnocB_builds h63 hu hRv hn hx hfo ?_
  intro fg2 U ys he hf ho hUk hUv hU
  refine compWithB_builds hc h63 K (.arr E) (.prod (.arr E) E) (bound := Tab.blockRows) (packT_tabSpecWF h63) hrW
    (Tab.unsnoc_wf hu hrW.2) hRk hRv hUk hUv (mapM_extends (fun h => get_app h) hR) hU hbr1 ho ?_
  intro fg3 C ys3 he3 hf3 ho3 hCk hCv hC
  have hCk' := ColsOf.shape _ hRk hCk
  have hCv' := ColsOf.shape _ hUv hCv
  refine projT_right_builds hc h63 hCk' hCv' hC hcW hSo hz1 hsc1 hbr2 ho3 ?_
  intro fg4 El ys4 he4 hf4 ho4 hEk hEv hEl
  refine projT_left_builds hc h63 hCk' hCv' (mapM_extends (fun h => get_app h) hC) hcW hSr hz2 hsc2 hbr3 ho4 ?_
  intro fg5 Re ys5 he5 hf5 ho5 hRek hRev hRe
  have := hkk fg5 (El, Re) (ys ++ ys3 ++ ys4 ++ ys5) (FExt.trans he (FExt.trans he3 (FExt.trans he4 he5)))
    (hf.trans (hf3.trans (hf4.trans hf5))) ho5 hEk hEv hRek hRev
    (by simpa [Array.append_assoc] using mapM_extends (fun h => get_app h) hEl)
    (by simpa [Array.append_assoc] using hRe)
  simpa [Array.append_assoc] using this

/-! ### `foldB` builds `Tab.foldRounds` from `idU`, `top` and `𝟘` -/

/-- The loop's answer registers `ps`, holding a state `(r, p, o')`, are read by `foldThree` as three tables whose last
    is of `O0`'s shape and holds `o'`. -/
theorem three_read {R0 Q0 O0 : TabB} {K E V : Obj} (hRk : ColsOf K R0.key) (hRv : ColsOf (.arr E) R0.val)
    (hQk : ColsOf K Q0.key) (hQv : ColsOf V Q0.val) (hOk : ColsOf K O0.key) (hOv : ColsOf V O0.val) {rs : Array Val}
    {ps : List Nat} (r : Tab K (.arr E)) (p o' : Tab K V)
    (hps : ps.mapM (fun i => rs[i]?) = some (stateVals r p o').toList) :
    ∃ R Q O : TabB, foldThree R0 Q0 O0 ps = Pure.pure (R, Q, O) ∧ ColsOf K O.key ∧ ColsOf V O.val ∧
      TabHolds O o' rs := by
  have hl : ps.length = R0.regs.length + Q0.regs.length + O0.regs.length := by
    rw [mapM_get_length hps]
    simp [TabB.regs_length hRk hRv r, TabB.regs_length hQk hQv p, TabB.regs_length hOk hOv o']; omega
  obtain ⟨R, Q, O, h3, s1, s2, s3, s4, s5, s6, hp, l1, l2, l3⟩ := tabsAt_three R0 Q0 O0 ps hl
  have hR : R.regs.length = (tabVals r).length := TabB.regs_length (ColsOf.shape _ hRk s1) (ColsOf.shape _ hRv s2) r
  have hQ : Q.regs.length = (tabVals p).length := TabB.regs_length (ColsOf.shape _ hQk s3) (ColsOf.shape _ hQv s4) p
  rw [hp, List.append_assoc] at hps
  simp only [List.append_assoc] at hps
  obtain ⟨-, m23⟩ := mapM_split hR hps
  obtain ⟨-, m3⟩ := mapM_split hQ m23
  exact ⟨R, Q, O, h3, ColsOf.shape _ hOk s5, ColsOf.shape _ hOv s6, m3⟩

theorem TabHolds.app {A B : Obj} {T : TabB} {X : Tab A B} {rs ys : Array Val} (h : TabHolds T X rs) :
    TabHolds T X (rs ++ ys) := mapM_get_app h

/-- **`peelB` builds `peel`** on a well-formed `rest`: the tables `P.1`, `P.2` hold the element read now and the rest
    (`peelB_left_builds`' conclusion). -/
def PeelSpec (I : Array Fun × Array Fun → Prop) (peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))) (peelB : TabB → Bld (TabB × TabB)) :
    Prop :=
  ∀ {rest rest' : Tab K (.arr E)} {el : Tab K E} {R : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB × TabB → Bld (Array Nat)} {out : Array Val}, ColsOf K R.key → ColsOf (.arr E) R.val →
    TabHolds R rest rs → rest.WF → peel rest = .ok (el, rest') → Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (P : TabB × TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf K P.1.key → ColsOf E P.1.val → ColsOf K P.2.key → ColsOf (.arr E) P.2.val →
      TabHolds P.1 el (rs ++ ys) → TabHolds P.2 rest' (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk P) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (peelB R >>= kk) rs out

/-- **`peelB E true` builds `Tab.peelL`** (the fold callers `flattenB`, `mapFoldB`): `PeelSpec` quantifies over every
    `rest`, and the kernel facts about `rest.val` hold of every one (`ltMask_agree`, `constOp_total`, `canOK_total` inside
    `unconsB_builds`; `hz1 hsc1 hz2 hsc2` by `zMax_ok`, `kseen_g`). -/
theorem peelL_spec {K E : Obj} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    PeelSpec I (K := K) (E := E) Tab.peelL (peelB E true) := by
  intro rest rest' el R fg rs kk out hRk hRv hR wr hp hfo hkk
  unfold Tab.peelL at hp
  obtain ⟨u, hu, hp⟩ := except_bind_ok hp
  obtain ⟨c, hcm1, hp⟩ := except_bind_ok hp
  obtain ⟨So, hSo, hp⟩ := except_bind_ok hp
  obtain ⟨el0, hcm2, hp⟩ := except_bind_ok hp
  obtain ⟨Sr, hSr, hp⟩ := except_bind_ok hp
  obtain ⟨r0, hcm3, hp⟩ := except_bind_ok hp
  cases hp
  obtain ⟨z1, hz1, hzs1⟩ := zMax_ok c.n
  obtain ⟨z2, hz2, hzs2⟩ := zMax_ok c.n
  exact peelB_left_builds hc h63 hRk hRv hR wr hu hcm1 hSo hSr hz1
    (fun es vs p k g f _ _ hks => hzs1 g (kseen_g hks).1 (kseen_g hks).2) hz2
    (fun es vs p k g f _ _ hks => hzs2 g (kseen_g hks).1 (kseen_g hks).2) hcm2 hcm3 hfo hkk

/-- **`peelB E false` builds `Tab.peelR`**: `peelL_spec`'s mirror (`unsnoc`). -/
theorem peelR_spec {K E : Obj} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) :
    PeelSpec I (K := K) (E := E) Tab.peelR (peelB E false) := by
  intro rest rest' el R fg rs kk out hRk hRv hR wr hp hfo hkk
  unfold Tab.peelR at hp
  obtain ⟨u, hu, hp⟩ := except_bind_ok hp
  obtain ⟨c, hcm1, hp⟩ := except_bind_ok hp
  obtain ⟨So, hSo, hp⟩ := except_bind_ok hp
  obtain ⟨el0, hcm2, hp⟩ := except_bind_ok hp
  obtain ⟨Sr, hSr, hp⟩ := except_bind_ok hp
  obtain ⟨r0, hcm3, hp⟩ := except_bind_ok hp
  cases hp
  obtain ⟨z1, hz1, hzs1⟩ := zMax_ok c.n
  obtain ⟨z2, hz2, hzs2⟩ := zMax_ok c.n
  exact peelB_right_builds hc h63 hRk hRv hR wr hu hcm1 hSo hSr hz1
    (fun es vs p k g f _ _ hks => hzs1 g (kseen_g hks).1 (kseen_g hks).2) hz2
    (fun es vs p k g f _ _ hks => hzs2 g (kseen_g hks).1 (kseen_g hks).2) hcm2 hcm3 hfo hkk

/-- **`stepB` builds `step`** on well-formed `P` and elements. -/
def StepSpec (I : Array Fun × Array Fun → Prop) (step : Tab K V → Tab K E → Except String (Tab K V)) (stepB : TabB → TabB → Bld TabB) : Prop :=
  ∀ {P : Tab K V} {el : Tab K E} {S : Tab K V} {Q El : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}, ColsOf K Q.key → ColsOf V Q.val → ColsOf K El.key →
    ColsOf E El.val → TabHolds Q P rs → TabHolds El el rs → P.WF → el.WF → step P el = .ok S → Ordered fg.1 → I fg →
    (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf K W.key → ColsOf V W.val → TabHolds W S (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (stepB Q El >>= kk) rs out

/-- A step may read the enclosing environment held in `base`. -/
def StepSpecFrom (I : Array Fun × Array Fun → Prop) (base : Array Val) (step : Tab K V → Tab K E → Except String (Tab K V)) (stepB : TabB → TabB → Bld TabB) : Prop :=
  ∀ {P : Tab K V} {el : Tab K E} {S : Tab K V} {Q El : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}, Extends base rs → ColsOf K Q.key → ColsOf V Q.val → ColsOf K El.key →
    ColsOf E El.val → TabHolds Q P rs → TabHolds El el rs → P.WF → el.WF → step P el = .ok S → Ordered fg.1 → I fg →
    (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf K W.key → ColsOf V W.val → TabHolds W S (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (stepB Q El >>= kk) rs out

/-- **`foldElse` builds `foldNext`** (`FoldElseSpec`), from `peelB` and `stepB` building `peel` and `step`, the kernels
    `packT`, `coreflB`, `compB`, `diffB`, `unionB` at well-formed tables (`foldNext_wf`); `Tab.comp` is `compGroups >>=
    compFrom blockRows` by `compWith_eq_from`. The kernel facts `CanOK`, `SelPre`, `zMax_ok` hold of every table (`canOK_total`, `selPre_total`). -/
theorem foldElse_builds_from {base : Array Val} {peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))}
    {step : Tab K V → Tab K E → Except String (Tab K V)} {peelB : TabB → Bld (TabB × TabB)}
    {stepB : TabB → TabB → Bld TabB} (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hpl : PeelSpec I peel peelB) (hst : StepSpecFrom I base step stepB)
    (hpeel : ∀ r p, peel r = .ok p → r.WF → p.1.WF ∧ p.2.WF) (hstep : ∀ P el t, step P el = .ok t → P.WF → el.WF → t.WF) :
    FoldElseSpecFrom I base peel step peelB stepB := by
  intro rest rest' P out P' out' R Q O fg rs hbase hRk hRv hQk hQv hOk hOv hR hQ hO wr wp wo hn hnext hfo hIg
  unfold foldNext at hnext
  obtain ⟨⟨el, r1⟩, hp, hnext⟩ := except_bind_ok hnext
  obtain ⟨s1, hs1, hnext⟩ := except_bind_ok hnext
  obtain ⟨s2, hs2, hnext⟩ := except_bind_ok hnext
  obtain ⟨d, hd, hnext⟩ := except_bind_ok hnext
  obtain ⟨c, hc, hnext⟩ := except_bind_ok hnext
  obtain ⟨x, hx, hnext⟩ := except_bind_ok hnext
  obtain ⟨u, hu, hnext⟩ := except_bind_ok hnext
  obtain ⟨o, ho, hnext⟩ := except_bind_ok hnext
  cases hnext
  obtain ⟨wel, wr1⟩ := hpeel _ _ hp wr
  have wc := Tab.comp_wf hc (Tab.dom_wf hd wel) wp
  have wx := Tab.diff_wf hx wp wc
  have wu := Tab.union_wf hu wo wx
  have wP : TabSpecWF I K V Tab.pack (fun T => packT T) := packT_tabSpecWF h63
  unfold foldElse
  refine hpl hRk hRv hR wr hp hfo ?_
  rintro fg1 ⟨El, R1⟩ ys1 he1 hf1 ho1 hElk hElv hR1k hR1v hEl hR1
  refine hst (fun h => get_app (hbase h)) hQk hQv hElk hElv hQ.app hEl wp wel hs1 ho1 (hf1.2.2 hIg) ?_
  rintro fg2 W1 ys2 he2 hf2 ho2 hW1k hW1v hW1
  refine wP hW1k hW1v hW1 (hstep _ _ _ hs1 wp wel) hs2 ho2 ?_
  rintro fg3 W2 ys3 he3 hf3 ho3 hW2s hW2s' hW2
  have hW2k : ColsOf K W2.key := ColsOf.shape _ hW1k hW2s
  have hW2v : ColsOf V W2.val := ColsOf.shape _ hW1v hW2s'
  obtain ⟨hcn, hck, -⟩ := TabHolds.parts hElk hEl
  obtain ⟨z, hz, hzs⟩ := zMax_ok el.n
  refine coreflB_dom_builds (R := el) (R' := d) (cs := El.key) (n := El.n) (z := z) h63 hElk
    (mapM_get_app (mapM_get_app hck)) (get_app (get_app hcn)) hd hz
    (fun es vs p k g f _ _ hks => hzs g (kseen_g hks).1 (kseen_g hks).2) ho3 ?_
  rintro fg4 U ys4 he4 hf4 ho4 hUs hUs' hU
  have hUk : ColsOf K U.key := ColsOf.shape _ hElk hUs
  have hUv : ColsOf K U.val := ColsOf.shape _ hElk hUs'
  refine compWithB_builds hT.catOff h63 K K V (bound := Tab.blockRows) (R := d) (S := P) (T := c) (R' := U) (S' := Q)
    wP (Tab.dom_wf hd wel) wp hUk hUv hQk hQv hU hQ.app.app.app.app
    (Tab.compWith_eq_from (bound := Tab.blockRows) hc (Tab.dom_wf hd wel) wp) ho4 ?_
  rintro fg5 Wc ys5 he5 hf5 ho5 hWcs hWcs' hWc
  have hWck : ColsOf K Wc.key := ColsOf.shape _ hUk hWcs
  have hWcv : ColsOf V Wc.val := ColsOf.shape _ hQv hWcs'
  refine diffB_builds hT h63 K V (R := P) (S := c) (T' := x) (R' := Q) (S' := Wc) hQk hQv hWck hWcv
    hQ.app.app.app.app.app hWc hx (selPre_total P c).1 (selPre_total P c).2.1 (selPre_total P c).2.2 ho5 ?_
  rintro fg6 Wx ys6 he6 hf6 ho6 hWxs hWxs' hWx
  have hWxk : ColsOf K Wx.key := ColsOf.shape _ hQk hWxs
  have hWxv : ColsOf V Wx.val := ColsOf.shape _ hQv hWxs'
  refine unionB_builds hT.catOff h63 K V (R := out) (S := x) (U := u) (R' := O) (S' := Wx) hOk hOv hWxk hWxv
    hO.app.app.app.app.app.app hWx hu (fun C _ => canOK_total C) ho6 ?_
  rintro fg7 Wu ys7 he7 hf7 ho7 hWus hWus' hWu
  have hWuk : ColsOf K Wu.key := ColsOf.shape _ hOk hWus
  have hWuv : ColsOf V Wu.val := ColsOf.shape _ hOv hWus'
  refine wP hWuk hWuv hWu wu ho ho7 ?_
  rintro fg8 Wo ys8 he8 hf8 ho8 hWos hWos' hWo
  refine ⟨fg8, ?_⟩
  rw [tabsRegs_eq]
  simp only [pure_bind]
  refine Builds.pure fun who => ?_
  have h1 : R1.regs.mapM (fun i => (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8)[i]?) = some (tabVals rest') :=
    hR1.app.app.app.app.app.app.app
  have h2 : W2.regs.mapM (fun i => (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8)[i]?) = some (tabVals P') :=
    hW2.app.app.app.app.app
  have hall : ([R1, W2, Wo].flatMap TabB.regs).mapM
      (fun i => (rs ++ ys1 ++ ys2 ++ ys3 ++ ys4 ++ ys5 ++ ys6 ++ ys7 ++ ys8)[i]?) =
      some (tabVals rest' ++ (tabVals P' ++ tabVals out')) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mapM_append]
    rw [h1, h2, hWo]
    rfl
  simpa [stateVals, List.append_assoc] using reads_of (who := who) hall

theorem foldElse_builds {peel : Tab K (.arr E) → Except String (Tab K E × Tab K (.arr E))}
    {step : Tab K V → Tab K E → Except String (Tab K V)} {peelB : TabB → Bld (TabB × TabB)}
    {stepB : TabB → TabB → Bld TabB} (hT : TagOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    (hpl : PeelSpec I peel peelB) (hst : StepSpec I step stepB)
    (hpeel : ∀ r p, peel r = .ok p → r.WF → p.1.WF ∧ p.2.WF) (hstep : ∀ P el t, step P el = .ok t → P.WF → el.WF → t.WF) :
    FoldElseSpec I peel step peelB stepB := by
  have hst' : StepSpecFrom I #[] step stepB := by
    intro P el S Q El fg rs kk out _
    exact @hst P el S Q El fg rs kk out
  intro rest rest' P out P' out' R Q O fg rs
  exact @foldElse_builds_from _ _ _ _ _ _ _ _ _ _ hT h63 hpl hst' hpeel hstep
    rest rest' P out P' out' R Q O fg rs (by simp [Extends])

/-! ### the step of a fold: `compTB (← pairB ..) s` builds `step` -/

/-- **`stepB = pb ≫ compTB · s ds` builds `step`** where the model's step is `mdl` (a pairing of `P` and `el`) followed
    by `compSel` with the table `Sm` of `s` (`SSpec`): `pb` builds `mdl` (`hpb`, `pairB_builds`'s conclusion), then
    `compTB_builds` on either branch of `ds`. `hD`: the context `compTB` runs `s` at holds of each pairing (`CompTBDom`). -/
theorem stepSpec_comp {M : Obj} {step : Tab K V → Tab K E → Except String (Tab K V)} {pb : TabB → TabB → Bld TabB}
    {mdl : Tab K V → Tab K E → Except String (Tab K M)} {Sm : Tab M V} {s : Dom → Bld TabB} {ds : Bool}
    {D : Dom → Array Val → Prop} {ran : Option (Nat × Cols)} {Tot : Tab K M → Tab M V → Prop}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hsel : CompSelSpec I K M V Tot Tab.bitsMax) (hs : SSpec I Sm s D)
    (hD : ∀ {P : Tab K V} {el : Tab K E} {T : Tab K M} (rs : Array Val), mdl P el = .ok T → CompTBDom D ran T rs ds)
    (hpb : ∀ {P : Tab K V} {el : Tab K E} {T : Tab K M} {Q El : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
      {kk : TabB → Bld (Array Nat)} {out : Array Val}, ColsOf K Q.key → ColsOf V Q.val → ColsOf K El.key →
      ColsOf E El.val → TabHolds Q P rs → TabHolds El el rs → P.WF → el.WF → mdl P el = .ok T → Ordered fg.1 →
      (∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
        Ordered fg2.1 → ColsOf K U.key → ColsOf M U.val → TabHolds U T (rs ++ ys) →
        ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) →
      ∃ fg', Builds abiOf I fg fg' (pb Q El >>= kk) rs out)
    (hstp : ∀ P el S', step P el = .ok S' → ∃ T, mdl P el = .ok T ∧ T.compSel Tab.bitsMax Sm = .ok S' ∧ Tot T Sm) :
    StepSpec I step (fun Q El => do compTB (← pb Q El) s ds ran) := by
  intro P el S Q El fg rs kk out hQk hQv hEk hEv hQ hEl wp wel hst hfo hIg hkk
  obtain ⟨T, hT, hc, hTot⟩ := hstp _ _ _ hst
  simp only [bind_assoc]
  refine hpb hQk hQv hEk hEv hQ hEl wp wel hT hfo ?_
  rintro fg2 U ys he hf ho hUk hUv hU
  refine compTB_builds hsel h63 hs hUk hUv hU (hD _ hT) hc hTot ho (hf.2.2 hIg) ?_
  rintro fg3 W ys3 he3 hf3 ho3 hWk hWv hW
  obtain ⟨e1, h1⟩ := he
  obtain ⟨e2, h2⟩ := he3
  have := hkk fg3 W (ys ++ ys3) ⟨e1 ++ e2, by rw [h2, h1, Array.append_assoc]⟩ (hf.trans hf3) ho3 hWk hWv
    (by simpa only [TabHolds, tabVals, Array.append_assoc] using hW)
  simpa only [Array.append_assoc] using this

/-- `stepSpec_comp` for `GenK.fold`'s step: `compTB (← pairB (.arr E) V E P el) s` (`EmitC` `.fold`), `mdl = Tab.pair`. -/
theorem stepSpec_left {E V : Obj} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    {step : Tab (.arr E) V → Tab (.arr E) E → Except String (Tab (.arr E) V)} {Sm : Tab (.prod V E) V}
    {s : Dom → Bld TabB} {ds : Bool} {D : Dom → Array Val → Prop} {ran : Option (Nat × Cols)}
    {Tot : Tab (.arr E) (.prod V E) → Tab (.prod V E) V → Prop} (hsel : CompSelSpec I (.arr E) (.prod V E) V Tot Tab.bitsMax)
    (hs : SSpec I Sm s D) (hD : ∀ {P : Tab (.arr E) V} {el : Tab (.arr E) E} {T} (rs : Array Val), P.pair el = .ok T →
      CompTBDom D ran T rs ds)
    (hstp : ∀ P el S', step P el = .ok S' →
      ∃ T, P.pair el = .ok T ∧ T.compSel Tab.bitsMax Sm = .ok S' ∧ Tot T Sm) :
    StepSpec I step (fun Q El => do compTB (← pairB (.arr E) V E Q El) s ds ran) := by
  refine stepSpec_comp (K := .arr E) (E := E) (V := V) (M := .prod V E) (Sm := Sm) (s := s) (ds := ds) (D := D) (ran := ran) (Tot := Tot) (pb := pairB (.arr E) V E) (mdl := fun P el => P.pair el) h63 hsel hs hD ?_ hstp
  intro P el T Q El fg rs kk out hQk hQv hEk hEv hQ hEl wp wel hT hfo hkk
  exact pairB_builds hc h63 wp wel hQk hQv hEk hEv hQ hEl hT hfo hkk

/-- `stepSpec_comp` for `GenK.foldr`'s step: `compTB (← pairB (.arr E) E V el P) s`, `mdl = fun P el => el.pair P`. -/
theorem stepSpec_right {E V : Obj} (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63)
    {step : Tab (.arr E) V → Tab (.arr E) E → Except String (Tab (.arr E) V)} {Sm : Tab (.prod E V) V}
    {s : Dom → Bld TabB} {ds : Bool} {D : Dom → Array Val → Prop} {ran : Option (Nat × Cols)}
    {Tot : Tab (.arr E) (.prod E V) → Tab (.prod E V) V → Prop} (hsel : CompSelSpec I (.arr E) (.prod E V) V Tot Tab.bitsMax)
    (hs : SSpec I Sm s D) (hD : ∀ {P : Tab (.arr E) V} {el : Tab (.arr E) E} {T} (rs : Array Val), el.pair P = .ok T →
      CompTBDom D ran T rs ds)
    (hstp : ∀ P el S', step P el = .ok S' →
      ∃ T, el.pair P = .ok T ∧ T.compSel Tab.bitsMax Sm = .ok S' ∧ Tot T Sm) :
    StepSpec I step (fun Q El => do compTB (← pairB (.arr E) E V El Q) s ds ran) := by
  refine stepSpec_comp (K := .arr E) (E := E) (V := V) (M := .prod E V) (Sm := Sm) (s := s) (ds := ds) (D := D) (ran := ran) (Tot := Tot) (pb := fun Q El => pairB (.arr E) E V El Q) (mdl := fun P el => el.pair P) h63 hsel hs hD ?_ hstp
  intro P el T Q El fg rs kk out hQk hQv hEk hEv hQ hEl wp wel hT hfo hkk
  exact pairB_builds hc h63 wel wp hEk hEv hQk hQv hEl hQ hT hfo hkk

/-- The first register of an array side holds its payload's count. -/
theorem Vals.regVals_arr{E : Obj} {n : USize} (x : Vals (.arr E) n) : ∃ t, x.regVals = .size x.1 :: t := by
  obtain ⟨c, lo, hi, f⟩ := x
  exact ⟨[Reg.put lo.enc, Reg.put hi.enc] ++ f.regVals, by simp [ValsB.regVals]⟩

/-- **`foldB` builds `Tab.foldRounds`**: the `n` arrays `x` of `E` (`X`, count in the register `n`) and the table `ev`
    (`Ev`, of `V` values) are the parameters; `foldRounds` runs from the diagonal `R0` of `x`, the cross `P0` of `x`
    and `Ev`'s values, and `𝟘`, for the payload's count plus two rounds, answering `Y`; `kk` continues with a table of
    `Y`'s sides holding `Y`. `peelB`, `stepB` and `packT` enter as `FoldElseSpec`, `FoldElseRuns`, `Grows` and `Typed`
    (`foldElse`), the kernels `crossB`, `coreflB` and `canonT` call as their answers. -/
theorem foldB_builds_from {base : Array Val} {E V C : Obj} {left : Bool}
    {peel : Tab (.arr E) (.arr E) → Except String (Tab (.arr E) E × Tab (.arr E) (.arr E))}
    {step : Tab (.arr E) V → Tab (.arr E) E → Except String (Tab (.arr E) V)} {stepB : TabB → TabB → Bld TabB}
    (hE : FoldElseSpecFrom I base peel step (peelB E left) stepB)
    (hpeel : ∀ r p, peel r = .ok p → r.WF → p.1.WF ∧ p.2.WF) (hstep : ∀ P el t, step P el = .ok t → P.WF → el.WF → t.WF)
    (hrun : ∀ R0 Q0 O0 : TabB, ColsOf (.arr E) R0.key → ColsOf (.arr E) R0.val → ColsOf (.arr E) Q0.key →
      ColsOf V Q0.val → ColsOf (.arr E) O0.key → ColsOf V O0.val → FoldElseRuns I (peelB E left) stepB R0 Q0 O0)
    (hGe : ∀ R Q O, Grows I (foldElse (peelB E left) stepB R Q O))
    (hTe : ∀ m R Q O, AllGe m R.regs → AllGe m Q.regs → AllGe m O.regs →
      Typed m (fun r : Array Nat => ∀ a ∈ r, m ≤ a) (foldElse (peelB E left) stepB R Q O))
    {n : Nat} {X : Cols} {ev : TabB} {nv Tv : USize} {x : Vals (.arr E) nv} {Ev : Tab C V}
    {x' : Vals (.arr E) Tv} {y' : Vals V Tv} {R0 : Tab (.arr E) (.arr E)} {P0 Z Y : Tab (.arr E) V}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    {kc d r : Enc} {f1 f2 : Option UInt64} {z1 z2 : Enc}
    (hbase : Extends base rs) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hXc : ColsOf (.arr E) X) (hevk : ColsOf C ev.key) (hevv : ColsOf V ev.val)
    (hn : rs[n]? = some (.size nv)) (hX : (Cols.regs X).mapM (fun i => rs[i]?) = some x.regVals)
    (hev : TabHolds ev Ev rs) (hcr : Vals.cross x Ev.val = .ok ⟨Tv, x', y'⟩)
    (hk : colConst Tv Ev.n.toUInt64 = .ok kc)
    (hd : kscan .div false .i64 .i64 Tv none [(Tv, .pos), (Tv, kc)] [] [] = .ok (d, f1))
    (hr : kscan .mod false .i64 .i64 Tv none [(Tv, .pos), (Tv, kc)] [] [] = .ok (r, f2))
    (hdom : Tab.idU x = .ok R0)
    (hz1 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 0 = .ok z1)
    (hsc1 : ∀ es vs p k g f, ValsB.cols x = .ok es → kasc nv es = .ok (vs, p) →
      kseen nv ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 nv (some z1) [(nv, z1), (nv, g)] [] [] = .ok r)
    (hcan : Tab.canon (⟨Tv, x', y'⟩ : Tab (.arr E) V) = .ok P0)
    (hz2 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) Tv 0 = .ok z2)
    (hsc2 : ∀ es vs p k g f, ValsB.cols (A := .prod (.arr E) V) (x', y') = .ok es → kasc Tv es = .ok (vs, p) →
      kseen Tv ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 Tv (some z2) [(Tv, z2), (Tv, g)] [] [] = .ok r)
    (hxw : Vals.WF x) (hcw : Tab.WF (⟨Tv, x', y'⟩ : Tab (.arr E) V))
    (hZ : Tab.zero = .ok Z) (hY : Tab.foldRounds peel step (x.1 + 2).toNat R0 P0 Z = .ok Y) (hfo : Ordered fg.1) (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf (.arr E) W.key → ColsOf V W.val → TabHolds W Y (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (foldB E V left n X ev stepB >>= kk) rs out := by
  rw [foldB_eq]
  obtain ⟨I1, S1, hUs, hsI1, hsI2, hsS1, hsS2, hr1, hs1⟩ := tabsAt_two ⟨n, X, []⟩ ev rs.size
  have hlev := mapM_get_length hev
  have hcI : ColsOf (.arr E) I1.key := ColsOf.shape _ hXc hsI1
  have hI1v : I1.val = [] := by
    have := hsI2; simp only [Cols.shape_eq_map, List.map_nil, List.map_eq_nil_iff] at this; exact this
  let pvl : List Val := (.size nv :: x.regVals) ++ tabVals Ev
  let A : List Nat := (TabB.regs ⟨n, X, []⟩) ++ ev.regs
  have hA : tabsRegs [⟨n, X, []⟩, ev] = Pure.pure A := by rw [tabsRegs_eq]; simp [A]
  have hAI : (TabB.regs ⟨n, X, []⟩).mapM (fun i => rs[i]?) = some (.size nv :: x.regVals) :=
    omapM_cons.mpr ⟨_, _, hn, by simpa [Cols.regs] using hX, rfl⟩
  have hAm : A.mapM (fun i => rs[i]?) = some pvl := by
    simp only [A, pvl]; rw [List.mapM_append, hAI, hev]; rfl
  have ha : ∀ who, A.toArray.mapM (reg rs who) = .ok pvl.toArray := fun _ => reads_of hAm
  have hAl : A.length = pvl.length := mapM_get_length hAm
  let P : TabB → Prop := fun W => ColsOf (.arr E) W.key ∧ ColsOf V W.val
  let o : Array Val := (tabVals Y).toArray
  have hB : ∃ fg1, Builds abiOf I fg fg1 (foldBody E V (peelB E left) stepB I1 S1 >>= answerRegs P) (rs ++ pvl.toArray) o := by
    have g : (I1.regs ++ S1.regs).mapM (fun i => (rs ++ pvl.toArray)[i]?) = some pvl := by
      rw [hr1, hs1, List.range'_append_1, ← List.length_append]
      have : (TabB.regs ⟨n, X, []⟩ ++ ev.regs).length = pvl.length := hAl
      rw [this]; exact mapM_range_append rs pvl
    obtain ⟨gI, gS⟩ := mapM_split (by rw [hr1, List.length_range']; exact mapM_get_length hAI) g
    have e1 : I1.regs = I1.n :: Cols.regs I1.key := by rw [TabB.regs_eq, hI1v]; simp [Cols.regs]
    have e2 : S1.regs = S1.n :: (Cols.regs S1.key ++ Cols.regs S1.val) := by simp [TabB.regs, Cols.regs_append]
    rw [e1] at gI
    rw [e2] at gS
    obtain ⟨hn1, gIk⟩ := mapM_get_cons gI
    obtain ⟨hn2, gS'⟩ := mapM_get_cons gS
    have hSk : ColsOf C S1.key := ColsOf.shape C hevk hsS1
    have hSv : ColsOf V S1.val := ColsOf.shape V hevv hsS2
    obtain ⟨gSk, gSv⟩ := mapM_split (ColsOf.regs_length hSk Ev.key) gS'
    obtain ⟨t, ht⟩ := Vals.regVals_arr x
    obtain ⟨p, mm, lo, hi, f, hIk, -⟩ := id hcI
    have hcol : Cols.regs I1.key = mm :: (lo :: hi :: Cols.regs f) := by rw [hIk]; simp [Cols.regs, Col.regs]
    have hmm : (rs ++ pvl.toArray)[mm]? = some (.size x.1) := by
      have := gIk; rw [hcol, ht] at this; exact (mapM_get_cons this).1
    have harr : arrCol "fold" I1.key = Pure.pure (mm, lo, hi, f) := by rw [hIk]; rfl
    unfold Plan.foldBody
    simp only [bind_assoc, harr, pure_bind]
    refine crossB_cross_builds (x := x) (y := Ev.val) hcr h63 hn1 hn2 hk hd hr hcI hSv gIk gSv hfo ?_
    intro fg2 T xs' ys' R he hf ho hs1' hs2' hext hTR
    dsimp only
    refine litE fun z R1 hz hE1 => ?_
    refine Builds.bind1F (Free.call1 _ _) (addB_builds (a := mm) (b := z) (av := x.1) (bv := 2) (hE1 (hext hmm)) hz)
      fun c R2 hc hE2 => ?_
    have e2 : Extends (rs ++ pvl.toArray) R2 := fun h => hE2 (hE1 (hext h))
    refine coreflB_dom_builds (R := ⟨nv, x, x⟩) (R' := R0) (cs := I1.key) (n := I1.n) (z := z1) h63 hcI
      (mapM_extends e2 gIk) (e2 hn1) hdom hz1 hsc1 ho ?_
    intro fg3 U ys he3 hf3 ho3 hUk hUv hU
    have e3 : Extends R (R2 ++ ys) := fun h => get_app (hE2 (hE1 h))
    have hcUk : ColsOf (.arr E) U.key := ColsOf.shape _ hcI hUk
    have hcUv : ColsOf (.arr E) U.val := ColsOf.shape _ hcI hUv
    have hxs' : ColsOf (.arr E) xs' := ColsOf.shape _ hcI hs1'
    have hys' : ColsOf V ys' := ColsOf.shape _ hSv hs2'
    refine canonT_builds (R := ⟨Tv, x', y'⟩) (R' := P0) (T := ⟨T, xs', ys'⟩) (z := z2) h63 hxs' hys' ?_ hcan hz2 hsc2
      ho3 ?_
    · show (T :: Cols.regs (xs' ++ ys')).mapM _ = _
      rw [Cols.regs_append]; exact mapM_extends e3 hTR
    intro fg4 U2 ys2 he4 hf4 ho4 hU2k hU2v hU2
    have hcU2k : ColsOf (.arr E) U2.key := ColsOf.shape _ hxs' hU2k
    have hcU2v : ColsOf V U2.val := ColsOf.shape _ hys' hU2v
    refine zeroB_builds hZ hcU2k hcU2v fun U3 ys3 hcU3k hcU3v hU3 => ?_
    have hcR : ((R2 ++ ys ++ ys2) ++ ys3)[c]? = some (.size (x.1 + 2)) := get_app (get_app (get_app hc))
    have hRU : TabHolds U R0 (R2 ++ ys ++ ys2 ++ ys3) := by
      unfold TabHolds; exact mapM_get_app (mapM_get_app hU)
    have hPU : TabHolds U2 P0 (R2 ++ ys ++ ys2 ++ ys3) := by
      unfold TabHolds; exact mapM_get_app hU2
    have hOU : TabHolds U3 Z (R2 ++ ys ++ ys2 ++ ys3) := by
      unfold TabHolds; exact hU3
    have hA3 : tabsRegs [U, U2, U3] = Pure.pure (U.regs ++ U2.regs ++ U3.regs) := by rw [tabsRegs_eq]; simp
    rw [foldRoundsB_eq]
    simp only [hA3, bind_assoc, pure_bind]
    obtain ⟨fg1, r', p', hp0, hL⟩ := foldLoop_builds_from (K := .arr E) hE hpeel hstep hcUk hcUv hcU2k hcU2v hcU3k hcU3v
      (hrun U U2 U3 hcUk hcUv hcU2k hcU2v hcU3k hcU3v) (fun h => get_app (get_app (get_app (e2 (get_app (hbase h)))))) ho4 (hf4.2.2 (hf3.2.2 (hf.2.2 hIg))) hcR hRU hPU hOU (Tab.idU_wf hdom hxw)
      (Tab.canon_wf hcan hcw) (Tab.zero_wf hZ) hY
    refine ⟨fg1, Builds.bind hL fun s xs hs => ?_⟩
    obtain ⟨Rr, Qq, Oo, h3, hOk, hOv, hOo⟩ := three_read hcUk hcUv hcU2k hcU2v hcU3k hcU3v r' p' Y (holds_of_reg (hs ""))
    simp only [h3, pure_bind]
    exact Builds.answerRegs (P := P) ⟨hOk, hOv⟩ (tabsRegs_eq _) fun who => by simpa [o] using reads_of (who := who) hOo
  obtain ⟨fg1, ⟨a1, ha1⟩, hb1, hB1⟩ := hB
  have hm1 : AllGe rs.size I1.regs := fun a ha => by rw [hr1, List.mem_range'_1] at ha; omega
  have hm2 : AllGe rs.size S1.regs := fun a ha => by rw [hs1, List.mem_range'_1] at ha; omega
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := A.length) (rs := rs)
    (Typed.foldBody (E := E) (V := V) (peelB := peelB E left) (step := stepB) hTe hm1 hm2)
  refine funT_builds (P := P) (Us := [I1, S1]) (ctys := ctys) (o := o) hA ha (by simpa [A] using hUs) (hB1 #[]) hfo
    (fun Ts => by
      rcases Ts with _ | ⟨I, _ | ⟨ev', _ | ⟨_, _⟩⟩⟩ <;> first | exact Grows.throw _ | exact Grows.foldBody hGe _ _)
    (fun U body xs R rtys h _ hR hy is => hcl U body _ R rtys h hR hy is) ?_
  intro U' ⟨hsk', hsv'⟩ fg2 Rr W ys he hf ho' hRr hW
  obtain ⟨AU, YU, u1, -, -, u4⟩ := tab_spec U'
  rw [tabsRegs_eq] at u1
  obtain rfl := (pure_inj u1).symm
  have hl : Rr.toList.length = ([U'].flatMap TabB.regs).length := by
    have h1 := mapM_ok_size (hRr "")
    simp only [o, List.size_toArray] at h1
    simp [h1, TabB.regs_length hsk' hsv' Y]
  obtain ⟨V', f1, f2, -, f4, f5⟩ := u4 Rr.toList [] hl
  rw [List.append_nil] at f1
  obtain rfl : W = V' := by
    have := pure_inj (hW.symm.trans f1); simp only [Prod.mk.injEq, List.cons.injEq, and_true] at this; exact this
  rw [tabsRegs_eq] at f2
  have f2' := pure_inj f2
  have hread := holds_of_reg (hRr "")
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at f2'
  rw [← f2'] at hread
  obtain ⟨e1', he1⟩ := he
  exact hkk fg2 W ys ⟨a1 ++ e1', by rw [he1, ha1, Array.append_assoc]⟩ (hb1.trans (GExt.funs ⟨e1', he1⟩ hf)) ho'
    (ColsOf.shape _ hsk' f4) (ColsOf.shape _ hsv' f5) (by simpa [o] using hread)

theorem foldB_builds {E V C : Obj} {left : Bool}
    {peel : Tab (.arr E) (.arr E) → Except String (Tab (.arr E) E × Tab (.arr E) (.arr E))}
    {step : Tab (.arr E) V → Tab (.arr E) E → Except String (Tab (.arr E) V)} {stepB : TabB → TabB → Bld TabB}
    (hE : FoldElseSpec I peel step (peelB E left) stepB)
    (hpeel : ∀ r p, peel r = .ok p → r.WF → p.1.WF ∧ p.2.WF) (hstep : ∀ P el t, step P el = .ok t → P.WF → el.WF → t.WF)
    (hrun : ∀ R0 Q0 O0 : TabB, ColsOf (.arr E) R0.key → ColsOf (.arr E) R0.val → ColsOf (.arr E) Q0.key →
      ColsOf V Q0.val → ColsOf (.arr E) O0.key → ColsOf V O0.val → FoldElseRuns I (peelB E left) stepB R0 Q0 O0)
    (hGe : ∀ R Q O, Grows I (foldElse (peelB E left) stepB R Q O))
    (hTe : ∀ m R Q O, AllGe m R.regs → AllGe m Q.regs → AllGe m O.regs →
      Typed m (fun r : Array Nat => ∀ a ∈ r, m ≤ a) (foldElse (peelB E left) stepB R Q O))
    {n : Nat} {X : Cols} {ev : TabB} {nv Tv : USize} {x : Vals (.arr E) nv} {Ev : Tab C V}
    {x' : Vals (.arr E) Tv} {y' : Vals V Tv} {R0 : Tab (.arr E) (.arr E)} {P0 Z Y : Tab (.arr E) V}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    {kc d r : Enc} {f1 f2 : Option UInt64} {z1 z2 : Enc}
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (hXc : ColsOf (.arr E) X) (hevk : ColsOf C ev.key) (hevv : ColsOf V ev.val)
    (hn : rs[n]? = some (.size nv)) (hX : (Cols.regs X).mapM (fun i => rs[i]?) = some x.regVals)
    (hev : TabHolds ev Ev rs) (hcr : Vals.cross x Ev.val = .ok ⟨Tv, x', y'⟩)
    (hk : colConst Tv Ev.n.toUInt64 = .ok kc)
    (hd : kscan .div false .i64 .i64 Tv none [(Tv, .pos), (Tv, kc)] [] [] = .ok (d, f1))
    (hr : kscan .mod false .i64 .i64 Tv none [(Tv, .pos), (Tv, kc)] [] [] = .ok (r, f2))
    (hdom : Tab.idU x = .ok R0)
    (hz1 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 0 = .ok z1)
    (hsc1 : ∀ es vs p k g f, ValsB.cols x = .ok es → kasc nv es = .ok (vs, p) →
      kseen nv ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 nv (some z1) [(nv, z1), (nv, g)] [] [] = .ok r)
    (hcan : Tab.canon (⟨Tv, x', y'⟩ : Tab (.arr E) V) = .ok P0)
    (hz2 : kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) Tv 0 = .ok z2)
    (hsc2 : ∀ es vs p k g f, ValsB.cols (A := .prod (.arr E) V) (x', y') = .ok es → kasc Tv es = .ok (vs, p) →
      kseen Tv ((es.map (·.1)).zip vs) = .ok (k, g, f) →
      ∃ r, kscan .max false .i64 .i64 Tv (some z2) [(Tv, z2), (Tv, g)] [] [] = .ok r)
    (hxw : Vals.WF x) (hcw : Tab.WF (⟨Tv, x', y'⟩ : Tab (.arr E) V))
    (hZ : Tab.zero = .ok Z) (hY : Tab.foldRounds peel step (x.1 + 2).toNat R0 P0 Z = .ok Y) (hfo : Ordered fg.1) (hIg : I fg)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf (.arr E) W.key → ColsOf V W.val → TabHolds W Y (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (foldB E V left n X ev stepB >>= kk) rs out := by
  have hE' : FoldElseSpecFrom I #[] peel step (peelB E left) stepB := by
    intro rest rest' P out P' out' R Q O fg rs _
    exact @hE rest rest' P out P' out' R Q O fg rs
  exact foldB_builds_from hE' hpeel hstep hrun hGe hTe (by simp [Extends]) h63 hXc hevk hevv hn hX hev
    hcr hk hd hr hdom hz1 hsc1 hcan hz2 hsc2 hxw hcw hZ hY hfo hIg hkk

end Rel.Lang.Plan
