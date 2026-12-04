module

public import Rel.Lang.PlanSpecPack
public import Rel.Lang.PlanSpecCuts
public import Rel.Lang.PlanSpecFix
public import Rel.Lang.PlanSpecPackSplit

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! # `compBlocksB` builds `Tab.compBlocks` (PLAN-THM-E9c)

The block loop of `compBlocksB` is `fixB`'s loop with a block number in the state: a round reads the accumulator `A` and
the number `j` (`tabsAt`), `packT`s `A`, builds block `j + 1`, `∪`s them and compares `j + 2` with the block count.
`compRound_builds` is `fixRound_builds` for it, `compLoop_builds` `fixLoop_builds`; the pack enters as `TabSpec` and the
block as `BlockSpec`, in the style of `UnionSpec`. -/

namespace Rel.Lang.Plan

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

open Rel Rel.Kernel

/-- A round of `compBlocksB`'s block loop on the state `st`: the accumulator (of `A0`'s shape) and the block number `j`;
    `blk` builds block `j + 1`, `Cn` holds the block count and `one` the size `1`. `compBlocksB`'s round is
    `compRoundB A0 C.n one (blk C R S)`. -/
def compRoundB (A0 : TabB) (Cn one : Nat) (blk : Nat → Bld TabB) (st : Array Nat) : Bld (Array Nat × Nat) := do
  let ([A], js) ← tabsAt [A0] st.toList | throw "comp: the loop state is not one table"
  let [j] := js | throw "comp: the loop state holds no block number"
  let j1 ← call1 (kernel% USize.add) #[j, one]
  let U ← unionB (← packT A) (← blk j1)
  pure ((← tabsRegs [U]).toArray.push j1, ← call1 (kernel% USize.decEq) #[← call1 (kernel% USize.add) #[j1, one], Cn])

/-- **A block builder builds the block function `bm`**: from registers `Rn` extending `rs0` whose register `j` holds the
    block number `jv`, where `bm jv` answers `Bk`, `blk j` builds a table of the sides `A`, `C` holding `Bk`. -/
def BlockSpec (I : Array Fun × Array Fun → Prop) (A C : Obj) (rs0 : Array Val) (bm : Nat → Except String (Tab A C)) (blk : Nat → Bld TabB) : Prop :=
  ∀ {j : Nat} {jv : USize} {Bk : Tab A C} {fg : Array Fun × Array Fun} {Rn : Array Val} {kk : TabB → Bld (Array Nat)}
    {out : Array Val}, Extends rs0 Rn → Rn[j]? = some (.size jv) → bm jv.toNat = .ok Bk → Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn' : Array Val), Extends Rn Rn' → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf A W.key → ColsOf C W.val → TabHolds W Bk Rn' →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) Rn' out) →
    ∃ fg', Builds abiOf I fg fg' (blk j >>= kk) Rn out

/-- `USize.add` of two registers holding the sizes `x`, `y` answers `x + y`. -/
theorem addB_buildsE {fg : Array Fun × Array Fun} {rs : Array Val} {a b : Nat} {x y : USize}
    (ha : rs[a]? = some (.size x)) (hb : rs[b]? = some (.size y)) {c : Nat → Bld (Array Nat)} {out : Array Val}
    (hc : ∀ (r : Nat) (R : Array Val), R[r]? = some (.size (x + y)) → Extends rs R →
      ∃ fg', Builds abiOf I fg fg' (c r) R out) :
    ∃ fg', Builds abiOf I fg fg' (call1 (kernel% USize.add) #[a, b] >>= c) rs out := by
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  refine call1E (vs := #[.size x, .size y]) (v := .size (x + y)) (by abiK) (by rop)
    (reads_of (l := [a, b]) (vs := [.size x, .size y]) (by simp [ha, hb])) ?_ rfl hc
  simp [arg, hsz]; rfl

/-- **One round of the block loop** from the state holding the accumulator `X` and the block number `i`
    (`X.pack = Y`, block `i + 1` is `Bk`, `Y ∪ Bk = X'`): it builds the registers of `X'`, of `i + 1` and the bit of
    `i + 2 = nb`. -/
theorem compRound_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A C : Obj} {A0 : TabB}
    {blk : Nat → Bld TabB} {bm : Nat → Except String (Tab A C)} {rs0 : Array Val} {Cn one : Nat} {nb i : USize}
    {X Y Bk X' : Tab A C} {fg : Array Fun × Array Fun}
    (hP : TabSpecWF I A C Tab.pack (fun T => packT T)) (hB : BlockSpec I A C rs0 bm blk)
    (hAk : ColsOf A A0.key) (hAv : ColsOf C A0.val) (hCn : rs0[Cn]? = some (.size nb))
    (hone : rs0[one]? = some (.size 1)) (hfo : Ordered fg.1) (hXW : X.WF)
    (hpack : X.pack = .ok Y) (hb : bm (i + 1).toNat = .ok Bk) (hu : Y.union Bk = .ok X') (hU : UnionPre Y Bk) :
    ∃ fg', Builds abiOf I fg fg'
      ((fun p => p.1.push p.2) <$> compRoundB A0 Cn one blk (List.range' rs0.size (A0.regs.length + 1)).toArray)
      (rs0 ++ (tabVals X ++ [Val.size i]).toArray) ((tabVals X' ++ [Val.size (i + 1), Val.bit (decide (i + 1 + 1 = nb))]).toArray) := by
  have hl : A0.regs.length = (tabVals X).length := TabB.regs_length hAk hAv X
  obtain ⟨L, Y0, h1, -, -, h4⟩ := tab_spec A0
  rw [tabsRegs_eq] at h1
  obtain rfl : A0.regs = L := by simpa using pure_inj h1
  obtain ⟨V, hV, hVr, -, hsk, hsv⟩ := h4 (List.range' rs0.size A0.regs.length) [rs0.size + A0.regs.length]
    (by simp)
  rw [tabsRegs_eq] at hVr
  have hVr' : V.regs = List.range' rs0.size A0.regs.length := by simpa using pure_inj hVr
  have hrd := mapM_range_append rs0 (tabVals X ++ [Val.size i])
  rw [List.length_append, List.length_singleton, ← hl, List.range'_concat, Nat.one_mul] at hrd
  obtain ⟨hXr, hir⟩ := mapM_split (by simp [hl]) hrd
  have hVX : TabHolds V X (rs0 ++ (tabVals X ++ [Val.size i]).toArray) := by unfold TabHolds; rw [hVr']; exact hXr
  have hj : (rs0 ++ (tabVals X ++ [Val.size i]).toArray)[rs0.size + A0.regs.length]? = some (.size i) := by
    exact (mapM_get_cons hir).1
  have hE0 : Extends rs0 (rs0 ++ (tabVals X ++ [Val.size i]).toArray) := fun h => get_app h
  have e : (List.range' rs0.size (A0.regs.length + 1)).toArray.toList =
      List.range' rs0.size A0.regs.length ++ [rs0.size + A0.regs.length] := by
    rw [List.toList_toArray, List.range'_concat, Nat.one_mul]
  unfold compRoundB
  rw [e, hV]
  simp only [pure_bind, map_bind, map_pure]
  refine addB_buildsE hj (hE0 hone) fun j1 R1 hj1 m1 => ?_
  refine hP (ColsOf.shape A hAk hsk) (ColsOf.shape C hAv hsv) (mapM_extends m1 hVX) hXW hpack hfo
    fun fg2 W ys he2 hf2 ho2 hW1 hW2 hW => ?_
  have hWk : ColsOf A W.key := ColsOf.shape A (ColsOf.shape A hAk hsk) hW1
  have hWv : ColsOf C W.val := ColsOf.shape C (ColsOf.shape C hAv hsv) hW2
  refine hB (fun h => get_app (m1 (hE0 h))) (get_app hj1) hb ho2 fun fg3 Bt Rn ext3 he3 hf3 ho3 hBk hBv hBt => ?_
  refine unionB_builds hc h63 A C hWk hWv hBk hBv (mapM_extends ext3 hW) hBt hu hU ho3
    fun fg4 U zs he4 hf4 ho4 hU1 hU2 hUr => ?_
  rw [tabsRegs_eq]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pure_bind]
  have hE4 : Extends (rs0 ++ (tabVals X ++ [Val.size i]).toArray) (Rn ++ zs) :=
    fun h => get_app (ext3 (get_app (m1 h)))
  have hj1' : (Rn ++ zs)[j1]? = some (.size (i + 1)) := get_app (ext3 (get_app hj1))
  refine addB_buildsE hj1' (hE4 (hE0 hone)) fun d1 R2 hd1 m2 => ⟨fg4, ?_⟩
  refine decEq_builds hd1 (m2 (hE4 (hE0 hCn))) fun d R3 hd m3 => Builds.pure fun who => ?_
  have hl : (U.regs ++ [j1, d]).mapM (fun x => R3[x]?) =
      some (tabVals X' ++ [Val.size (i + 1), Val.bit (decide (i + 1 + 1 = nb))]) := by
    rw [List.mapM_append, mapM_extends (fun h => m3 (m2 h)) hUr]
    simp [m3 (m2 hj1'), hd, tabVals]
  simpa using reads_of (who := who) hl

theorem usize_succ_toNat (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {i : USize} (h : i.toNat < 2 ^ 63) :
    (i + 1).toNat = i.toNat + 1 := by
  have := USize.toNat_lt_size (2 ^ 63 : USize)
  rw [h63] at this
  have hs : (2 : Nat) ^ System.Platform.numBits = USize.size := rfl
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]

/-- **The block loop of `compBlocksB`** from the state `init` holding the block `X0` and the number `0`, the register `Cn`
    the block count `nb ≥ 2`: where `compBlocks`' fold over the blocks `1 … nb - 1` answers `Yf` from `X0`, the loop
    builds the registers of `Yf` and a last block number. `hU` is `∪`'s kernel premise at each round. -/
theorem compLoop_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {A C : Obj} {A0 : TabB}
    {blk : Nat → Bld TabB} {bm : Nat → Except String (Tab A C)} {rs0 : Array Val} {Cn one : Nat} {nb : USize}
    {X0 Yf : Tab A C} {fg : Array Fun × Array Fun} {init : Array Nat} {msg : String}
    (hP : TabSpecWF I A C Tab.pack (fun T => packT T)) (hB : BlockSpec I A C rs0 bm blk)
    (hAk : ColsOf A A0.key) (hAv : ColsOf C A0.val) (hCn : rs0[Cn]? = some (.size nb))
    (hone : rs0[one]? = some (.size 1)) (hfo : Ordered fg.1) (hX0 : X0.WF)
    (hBW : ∀ j Bk, j + 1 < nb.toNat → bm (j + 1) = .ok Bk → Bk.WF) (hsz : init.size = A0.regs.length + 1)
    (hi : init.mapM (reg rs0 "loop") = .ok (tabVals X0 ++ [Val.size 0]).toArray) (h2 : 2 ≤ nb.toNat)
    (hnb : nb.toNat < 2 ^ 63)
    (hY : (List.range (nb.toNat - 1)).foldlM (fun acc j => do (← acc.pack).union (← bm (j + 1))) X0 = .ok Yf)
    (hU : ∀ i acc Y Bk, i + 1 < nb.toNat →
      (List.range i).foldlM (fun acc j => do (← acc.pack).union (← bm (j + 1))) X0 = .ok acc →
      acc.pack = .ok Y → bm (i + 1) = .ok Bk → UnionPre Y Bk) :
    ∃ fg1 i, Builds abiOf I fg fg1 (loop Cn init msg (compRoundB A0 Cn one blk)) rs0 (tabVals Yf ++ [Val.size i]).toArray := by
  let step : Tab A C → Nat → Except String (Tab A C) := fun acc j => do (← acc.pack).union (← bm (j + 1))
  let Iv : Nat → Array Val → Prop := fun left s => ∃ (i : USize) (acc : Tab A C), s = (tabVals acc ++ [Val.size i]).toArray ∧
    i.toNat + left = nb.toNat ∧ i.toNat + 2 ≤ nb.toNat ∧ (List.range i.toNat).foldlM step X0 = .ok acc ∧
    (List.range' i.toNat (nb.toNat - 1 - i.toNat)).foldlM step acc = .ok Yf ∧ acc.WF
  let J : Array Val → Prop := fun o => ∃ i, o = (tabVals Yf ++ [Val.size i]).toArray
  have hsl : ∀ acc : Tab A C, ∀ i : USize, (tabVals acc ++ [Val.size i]).toArray.size = init.size := fun acc i => by
    simp [hsz, ← TabB.regs_length hAk hAv acc]
  have hround : ∀ j (s : Array Val), Iv (j + 1) s → ∃ (s' : Array Val) (bt : Bool) (fg' : Array Fun × Array Fun),
      s'.size = init.size ∧ (if bt then J s' else Iv j s') ∧ Builds abiOf I fg fg'
        ((fun p => p.1.push p.2) <$> compRoundB A0 Cn one blk (List.range' rs0.size init.size).toArray)
        (rs0 ++ s) (s'.push (.bit bt)) := by
    rintro j s ⟨i, acc, rfl, hj, hi2, hpre, hrest, hacc⟩
    obtain ⟨k, hk⟩ : ∃ k, nb.toNat - 1 - i.toNat = k + 1 := ⟨nb.toNat - 2 - i.toNat, by omega⟩
    rw [hk, List.range'_succ, List.foldlM_cons] at hrest
    obtain ⟨acc', hst, hrest'⟩ := except_bind_ok hrest
    obtain ⟨Y, hpk, h⟩ := except_bind_ok hst
    obtain ⟨Bk, hbk, hun⟩ := except_bind_ok h
    have hi1 := usize_succ_toNat h63 (i := i) (by omega)
    obtain ⟨fg', hB'⟩ := compRound_builds hc h63 (i := i) (nb := nb) hP hB hAk hAv hCn hone hfo hacc hpk (by rw [hi1]; exact hbk)
      hun (hU _ _ _ _ (by omega) hpre hpk hbk)
    refine ⟨(tabVals acc' ++ [Val.size (i + 1)]).toArray, decide (i + 1 + 1 = nb), fg', hsl acc' (i + 1), ?_,
      by rw [hsz]; simpa using hB'⟩
    have hd : (i + 1 + 1 = nb) ↔ i.toNat + 2 = nb.toNat := by
      rw [← USize.toNat_inj, usize_succ_toNat h63 (by omega), hi1]
    by_cases hq : i.toNat + 2 = nb.toNat
    · have hb : decide (i + 1 + 1 = nb) = true := decide_eq_true (hd.2 hq)
      rw [hb, if_pos rfl]
      obtain rfl : k = 0 := by omega
      simp only [List.range'_zero, List.foldlM_nil] at hrest'
      exact ⟨i + 1, by rw [Except.ok.inj hrest']⟩
    · have hb : decide (i + 1 + 1 = nb) = false := decide_eq_false fun h => hq (hd.1 h)
      rw [hb]
      simp only [Bool.false_eq_true, if_false]
      refine ⟨i + 1, acc', rfl, by omega, by omega, ?_, ?_, Tab.union_wf hun (Tab.pack_wf hpk hacc)
        (hBW i.toNat Bk (by omega) hbk)⟩
      · rw [hi1, List.range_succ, List.foldlM_append, hpre]
        simp only [List.foldlM_cons, List.foldlM_nil]
        show (step acc i.toNat >>= fun a => pure a) = _
        rw [hst]; rfl
      · rw [hi1, show nb.toNat - 1 - (i.toNat + 1) = k by omega]
        exact hrest'
  have hI0 : Iv nb.toNat (tabVals X0 ++ [Val.size 0]).toArray :=
    ⟨0, X0, rfl, by simp, by simpa using h2, by simp; rfl, by simpa [List.range_eq_range'] using hY, hX0⟩
  obtain ⟨j0, hj0⟩ : ∃ j, nb.toNat = j + 1 := ⟨nb.toNat - 1, by omega⟩
  obtain ⟨s1, bt1, fg1, -, -, hB1⟩ := hround j0 _ (hj0 ▸ hI0)
  refine ⟨fg1, ?_⟩
  obtain ⟨o, ⟨io, rfl⟩, hB⟩ := Builds.loop (abi := abiOf) (Iv := Iv) (J := J) (init := init) (msg := msg) (fg := fg)
    (fg1 := fg1) (b := compRoundB A0 Cn one blk) (c := nb) (rs := rs0) (s₀ := (tabVals X0 ++ [Val.size 0]).toArray) hCn
    hi hI0 (fun s ⟨i, _, _, h1, h2', _⟩ => by omega) fun j s hs hI => by
      obtain ⟨s', bt, fg', hs', hc', hB'⟩ := hround j s hI
      obtain rfl : fg' = fg1 := Builds.fg_unique hB' hB1 (by simp [hs, hsl])
      exact ⟨s', bt, hs', hc', hB'⟩
  exact ⟨io, hB⟩

/-! ### `Grows`, `Typed` of `compBlocksB`'s parts (`funT_builds`' `hb`, `hty`) -/

/-- A builder that `Grows` keeps the functions `Ordered`: what a continuation asks of the functions a build leaves. -/
theorem Builds.ordered {abi : String → Option Kernel} {fg fg' : Array Fun × Array Fun} {b : Bld (Array Nat)}
    {rs out : Array Val} (hB : Builds abi I fg fg' b rs out) (hg : Grows I b) (ho : Ordered fg.1) : Ordered fg'.1 := by
  obtain ⟨-, -, h⟩ := hB
  obtain ⟨js, xs, r, hr, -, -⟩ := h #[]
  exact ((hg _ _ _ hr) ho (fun j hj => by simp [Instr.callsB] at hj)).1

/-- The builders `compBlocksB` is made of, closing on their own `Grows` lemmas. -/
local macro "growsB" : tactic => `(tactic| repeat' first
  | exact Grows.pure _ | exact Grows.throw _ | (with_reducible refine Grows.bind ?_ (fun _ => ?_))
  | (with_reducible refine Grows.ite ?_ ?_) | (with_reducible refine Grows.mapM (fun _ => ?_) _)
  | exact Grows.lit _ | exact Grows.call1 _ _ | exact Grows.callK _ _ | exact Grows.nth _ _ _
  | exact Grows.ctorB _ _ _ | exact Grows.listB _ | exact Grows.srcB _ _ | exact Grows.mapB _ _ _ _ _ _ _ _
  | exact Grows.u64B _ | exact Grows.gatherB _ _ _ _ | exact Grows.prefixB _ _ _ | exact Grows.expandB _ _
  | exact Grows.withRegs _ _ | exact Grows.cellsBoundB _ _ _ | exact Grows.scanB _ _ _ _ _ | exact Grows.wordsB _ _
  | exact Grows.gatherCols _ _ _ _ | exact Grows.whereB _ _ | exact Grows.guard _ _ _
  | exact Grows.of_pure (regsOf_eq _) | dsimp only | split)

theorem Grows.mapWB (op : Kernel.Op) (n a b : Nat) (ps : List (Kernel.Op × Nat)) : Grows I (Plan.mapWB op n a b ps) := by
  unfold Plan.mapWB; growsB

theorem Grows.clampB (n x c : Nat) : Grows I (Plan.clampB n x c) := by
  unfold Plan.clampB
  exact (Grows.lit _).bind fun _ => (Grows.u64B _).bind fun _ => Grows.mapWB _ _ _ _ _

theorem Grows.keepB (T : TabB) (b : Nat) : Grows I (Plan.keepB T b) := by
  unfold Plan.keepB
  exact (Grows.whereB _ _).bind fun ⟨_, _⟩ => (Grows.gatherCols _ _ _ _).bind fun _ =>
    (Grows.gatherCols _ _ _ _).bind fun _ => Grows.pure _

theorem Grows.compOneB (R S : TabB) : Grows I (Plan.compOneB R S) := by
  unfold Plan.compOneB
  refine Grows.funT fun Us => ?_
  rcases Us with _ | ⟨T1, _ | ⟨T2, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Grows.throw _
  exact (Grows.groupsB _ _).bind fun x => Grows.compFromB _ _ x

theorem Grows.iteFlat {c : Nat} {ks vs : Cols} {w : Nat} {b : Bld TabB} (hb : Grows I b) :
    Grows I (Plan.iteFlat c ks vs w b) := by
  unfold Plan.iteFlat
  refine hb.bind fun T => ?_
  rw [regsOf_eq, pure_bind]
  split
  · exact Grows.pure _
  · exact (Grows.throw _).bind fun _ => Grows.pure _

theorem Grows.iteT {c : Nat} {ks vs : Cols} {t e : Bld TabB} (ht : Grows I t) (he : Grows I e) :
    Grows I (Plan.iteT c ks vs t e) := by
  unfold Plan.iteT
  rw [regsOf_eq, pure_bind]
  exact (Grows.ite (Grows.iteFlat (I := I) (Grows.funT fun _ => ht)) (Grows.iteFlat (I := I) (Grows.funT fun _ => he))).bind fun _ =>
    (Grows.withRegs _ _).bind fun ⟨_, _⟩ => (Grows.nth _ _ _).bind fun _ => Grows.pure _

theorem Grows.col1 (cs : Cols) : Grows I (Plan.col1 cs) := by
  unfold Plan.col1; split
  · exact Grows.pure _
  · exact Grows.throw _

-- The registers `withRegs` hands back are among those it was given.
mutual
theorem Typed.withRegs {m : Nat} : ∀ (cs : Cols) (rs : List Nat), AllGe m rs →
    Typed m (fun r => AllGe m (Cols.regs r.1) ∧ AllGe m r.2) (withRegs cs rs)
  | [], rs, h => by unfold Rel.Lang.Plan.withRegs; exact Typed.pure ⟨fun a ha => by simp [Cols.regs] at ha, h⟩
  | c :: cs, rs, h => by
    unfold Rel.Lang.Plan.withRegs
    exact (Typed.withReg c rs h).bind fun ⟨c', rs1⟩ h1 => (Typed.withRegs cs rs1 h1.2).bind fun ⟨cs', rs2⟩ h2 =>
      Typed.pure ⟨fun a ha => by
        simp only [Cols.regs, List.mem_append] at ha; exact ha.elim (h1.1 a) (h2.1 a), h2.2⟩
theorem Typed.withReg {m : Nat} : ∀ (c : Col) (rs : List Nat), AllGe m rs →
    Typed m (fun r => AllGe m (Col.regs r.1) ∧ AllGe m r.2) (withReg c rs)
  | .atom p t e, r :: rs, h => by
    unfold Rel.Lang.Plan.withReg
    exact Typed.pure ⟨fun a ha => by simp [Col.regs] at ha; subst ha; exact h _ (by simp),
      fun a ha => h a (by simp [ha])⟩
  | .atom p t e, [], h => by unfold Rel.Lang.Plan.withReg; exact Typed.throw _
  | .arr p m' lo hi f, a :: b :: d :: rs, h => by
    unfold Rel.Lang.Plan.withReg
    exact (Typed.withRegs f rs fun x hx => h x (by simp [hx])).bind fun ⟨f', rs1⟩ h1 =>
      Typed.pure ⟨fun x hx => by
        simp only [Col.regs, List.cons_append, List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact h _ (by simp)
        · exact h _ (by simp)
        · exact h _ (by simp)
        · exact h1.1 x hx, h1.2⟩
  | .arr p m' lo hi f, [], h => by unfold Rel.Lang.Plan.withReg; exact Typed.throw _
  | .arr p m' lo hi f, [_], h => by unfold Rel.Lang.Plan.withReg; exact Typed.throw _
  | .arr p m' lo hi f, [_, _], h => by unfold Rel.Lang.Plan.withReg; exact Typed.throw _
  | .sum p tag x y, a :: rs, h => by
    unfold Rel.Lang.Plan.withReg
    exact (Typed.withRegs x rs fun z hz => h z (by simp [hz])).bind fun ⟨x', rs1⟩ h1 =>
      (Typed.withRegs y rs1 h1.2).bind fun ⟨y', rs2⟩ h2 => Typed.pure ⟨fun z hz => by
        simp only [Col.regs, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | hz | hz
        · exact h _ (by simp)
        · exact h1.1 z hz
        · exact h2.1 z hz, h2.2⟩
  | .sum p tag x y, [], h => by unfold Rel.Lang.Plan.withReg; exact Typed.throw _
end

theorem Typed.mapWB {m : Nat} {op : Kernel.Op} {n a b : Nat} {ps : List (Kernel.Op × Nat)} (hn : m ≤ n) (ha : m ≤ a)
    (hb : m ≤ b) (hps : ∀ p ∈ ps, m ≤ p.2) : Typed m (fun r => m ≤ r) (Plan.mapWB op n a b ps) := by
  unfold Plan.mapWB
  refine (Typed.lit _).bind fun r1 h1 => (Typed.lit _).bind fun r2 h2 => (Typed.lit _).bind fun r3 h3 =>
    (Typed.lit _).bind fun r4 h4 => (Typed.ctorB (by simp) (by simp) 0).bind fun r5 h5 =>
    (Typed.srcB hn ha).bind fun r6 h6 => (Typed.srcB hn hb).bind fun r7 h7 =>
    (Typed.listB (by simp [AllGe, h6, h7])).bind fun r8 h8 => (Typed.listB (by simp [AllGe])).bind fun r9 h9 =>
    (Typed.mapM (Q := fun r => m ≤ r) fun ⟨o, w⟩ hw => (Typed.lit _).bind fun r h =>
      Typed.ctorB (by simp [h, hps _ hw]) (by simp) 0).bind fun l hl =>
    (Typed.listB hl).bind fun r10 h10 => (Typed.callK ?_).bind fun rs hrs => Typed.nth hrs 0 _
  simp [h1, h2, h3, h4, h5, h8, h9, h10]; omega

theorem Typed.clampB {m n x c : Nat} (hn : m ≤ n) (hx : m ≤ x) :
    Typed m (fun r => m ≤ r) (Plan.clampB n x c) := by
  unfold Plan.clampB
  exact (Typed.lit _).bind fun z hz => Typed.u64B.bind fun u hu =>
    Typed.mapWB hn hx hx (by simp [hz, hu])

theorem Typed.keepB {m : Nat} {T : TabB} {b : Nat} (hT : AllGe m T.regs) (hb : m ≤ b) :
    Typed m (fun U => AllGe m U.regs) (Plan.keepB T b) := by
  have hn : m ≤ T.n := hT _ (by rw [TabB.regs_eq]; simp)
  have hk : AllGe m (Cols.regs T.key) := fun a ha => hT a (by rw [TabB.regs_eq]; simp [ha])
  have hv : AllGe m (Cols.regs T.val) := fun a ha => hT a (by rw [TabB.regs_eq]; simp [ha])
  unfold Plan.keepB
  refine (Typed.whereB hn hb).bind fun ⟨k, sel⟩ hks => ?_
  refine (Typed.gatherCols hks.1 _ _ hn hk).bind fun ck hck => (Typed.gatherCols hks.1 _ _ hn hv).bind
    fun cv hcv => Typed.pure ?_
  intro a ha
  simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | ha | ha
  · exact hks.1
  · exact hck a ha
  · exact hcv a ha

theorem Typed.compOneB {m : Nat} {R S : TabB} (hR : AllGe m R.regs) (hS : AllGe m S.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.compOneB R S) := by
  unfold Plan.compOneB
  refine Typed.funT (fun a ha => ?_) fun Us hU => ?_
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at ha
    exact ha.elim (hR a) (hS a)
  rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Typed.throw _
  have hm1 : AllGe m R1.regs := fun a ha => hU a (by simp [ha])
  have hm2 : AllGe m S1.regs := fun a ha => hU a (by simp [ha])
  exact (Typed.groupsB hm1 hm2).bind fun x hx => Typed.compFromB hm1 hm2 hx

theorem Typed.iteFlat {m c w : Nat} {ks vs : Cols} {b : Bld TabB} (hb : Typed m (fun U => AllGe m U.regs) b) :
    Typed m (fun r => ∀ a ∈ r, m ≤ a) (Plan.iteFlat c ks vs w b) := by
  unfold Plan.iteFlat
  refine hb.bind fun T hT => ?_
  rw [regsOf_eq, pure_bind]
  have hn : m ≤ T.n := hT _ (by rw [TabB.regs_eq]; simp)
  have hr : AllGe m (Cols.regs (T.key ++ T.val)) := fun a ha => hT a (by simp [TabB.regs, ha])
  split
  · exact Typed.pure fun a ha => by
      simp only [Array.mem_append, List.mem_toArray] at ha
      rcases ha with ha | ha
      · simp at ha; omega
      · exact hr a ha
  · exact (Typed.throw (Q := fun _ => True) _).bind fun _ _ => Typed.pure fun a ha => by
      simp only [Array.mem_append, List.mem_toArray] at ha
      rcases ha with ha | ha
      · simp at ha; omega
      · exact hr a ha

theorem Typed.iteT {m c : Nat} {ks vs : Cols} {t e : Bld TabB} (hc : m ≤ c)
    (ht : Typed m (fun U => AllGe m U.regs) t) (he : Typed m (fun U => AllGe m U.regs) e) :
    Typed m (fun U => AllGe m U.regs) (Plan.iteT c ks vs t e) := by
  unfold Plan.iteT
  rw [regsOf_eq, pure_bind]
  refine (Typed.ite hc (Typed.iteFlat (Typed.funT (by simp [AllGe]) fun _ _ => ht))
    (Typed.iteFlat (Typed.funT (by simp [AllGe]) fun _ _ => he))).bind fun rs hrs => ?_
  refine (Typed.withRegs _ _ fun a ha => hrs a (by simpa using List.mem_of_mem_drop ha)).bind
    fun ⟨cs, rest⟩ hcs => (Typed.nth hrs 0 _).bind fun n0 hn0 => Typed.pure ?_
  intro a ha
  simp only [TabB.regs, List.take_append_drop, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact hn0
  · exact hcs.1 a ha

/-! ### `Grows`, `Typed` of `packB`, `packT` -/

theorem Grows.packWidthsB (o : Bool) (n lo hi : Nat) : Grows I (Plan.packWidthsB o n lo hi) := by
  unfold Plan.packWidthsB
  split
  · exact (Grows.wordsB _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
      (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => Grows.pure _
  · exact (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => Grows.pure _

theorem Grows.packWideB (k m T : Nat) : Grows I (Plan.packWideB k m T) := by
  unfold Plan.packWideB
  split
  · exact Grows.lit _
  · exact (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => Grows.call1 _ _

theorem Grows.cellsLayB (n w P : Nat) : Grows I (Plan.cellsLayB n w P) := by
  unfold Plan.cellsLayB
  exact (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.scanB _ _ _ _ _).bind fun _ =>
    (Grows.nth _ _ _).bind fun _ => Grows.pure _

/-- Induction on `Col.sizes`, the measure `packB` terminates by. -/
theorem Grows.packB (k : Nat) : ∀ (o : Bool) (n : Nat) (cs : Cols), Grows I (Plan.packB o k n cs) := by
  intro o n cs
  induction hs : Col.sizes cs using Nat.strongRecOn generalizing o n cs with
  | _ s ih =>
    unfold Plan.packB
    refine Grows.mapM (fun x => ?_) _
    obtain ⟨c, hc⟩ := x
    have hle := Col.size_le_of_mem hc
    rcases c with ⟨p, t, e⟩ | ⟨p, m, lo, hi, f⟩ | ⟨p, tag, x, y⟩
    · exact Grows.pure _
    · have hf : Col.sizes f < s := by simp [Col.size] at hle; omega
      refine (Grows.cellsBoundB _ _ _).bind fun _ => (Grows.packWidthsB _ _ _ _).bind fun ⟨sw, w⟩ =>
        (Grows.prefixB _ _ _).bind fun ⟨P, T⟩ => ?_
      dsimp only
      have hkeep : Grows I (Plan.packB false k m f >>= fun f' => regsOf [Col.arr p m lo hi f'] >>= fun L =>
          (Pure.pure L.toArray : Bld (Array Nat))) :=
        (ih _ hf false m f rfl).bind fun _ => (Grows.of_pure (regsOf_eq _)).bind fun _ => Grows.pure _
      refine (Grows.packWideB _ _ _).bind fun wide => (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
        (Grows.ite hkeep (Grows.ite hkeep ?_)).bind fun rs => (Grows.withRegs _ _).bind fun x => ?_
      · refine (Grows.expandB _ _).bind fun ⟨T', G, u⟩ => (Grows.gatherB _ _ _ _).bind fun _ =>
          (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun g =>
          (Grows.cellsLayB _ _ _).bind fun ⟨lo', hi'⟩ => ?_
        dsimp only
        split
        · refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
            (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.pure _).bind fun _ => ?_
          split
          · exact (ih _ (by omega) false T' g rfl).bind fun _ => (Grows.of_pure (regsOf_eq _)).bind fun _ =>
              Grows.pure _
          · exact Grows.throw _
        · refine (Grows.pure _).bind fun _ => ?_
          split
          · exact (ih _ (by omega) false T' g rfl).bind fun _ => (Grows.of_pure (regsOf_eq _)).bind fun _ =>
              Grows.pure _
          · exact Grows.throw _
      · rcases x with ⟨_ | ⟨c, _ | _⟩, _⟩
        all_goals first | exact Grows.pure _ | exact Grows.throw _
    · have hx : Col.sizes x < s := by simp [Col.size] at hle; omega
      have hy : Col.sizes y < s := by simp [Col.size] at hle; omega
      exact (ih _ hx true n x rfl).bind fun _ => (ih _ hy true n y rfl).bind fun _ => Grows.pure _

theorem Grows.packT (T : TabB) (k : Nat) : Grows I (Plan.packT T k) := by
  unfold Plan.packT
  refine Grows.funT fun Us => ?_
  rcases Us with _ | ⟨T1, _ | ⟨T2, Us⟩⟩ <;> try exact Grows.throw _
  exact (Grows.packB _ _ _ _).bind fun _ => (Grows.packB _ _ _ _).bind fun _ => Grows.pure _

theorem Typed.packWidthsB {m : Nat} {o : Bool} {n lo hi : Nat} (hn : m ≤ n) (hlo : m ≤ lo) (hhi : m ≤ hi) :
    Typed m (fun r : Nat × Nat => m ≤ r.1 ∧ m ≤ r.2) (Plan.packWidthsB o n lo hi) := by
  unfold Plan.packWidthsB
  split
  · exact Typed.wordsB.bind fun z hz => (Typed.mapB hn hlo hz).bind fun s hs => (Typed.mapB hn hhi hz).bind
      fun e he => (Typed.mapB hn he hs).bind fun w hw => Typed.pure ⟨hs, hw⟩
  · exact (Typed.mapB hn hhi hlo).bind fun w hw => Typed.pure ⟨hlo, hw⟩

theorem Typed.packWideB {m k mm T : Nat} (hm : m ≤ mm) (hT : m ≤ T) :
    Typed m (fun r => m ≤ r) (Plan.packWideB k mm T) := by
  unfold Plan.packWideB
  split
  · exact Typed.lit _
  · exact (Typed.lit _).bind fun l hl => (Typed.call1 (by simp [hm, hl])).bind fun q hq =>
      Typed.call1 (by simp [hq, hT])

theorem Typed.cellsLayB {m n w P : Nat} (hn : m ≤ n) (hw : m ≤ w) (hP : m ≤ P) :
    Typed m (fun r : Nat × Nat => m ≤ r.1 ∧ m ≤ r.2) (Plan.cellsLayB n w P) := by
  unfold Plan.cellsLayB
  exact (Typed.mapB hn hP hw).bind fun a ha => (Typed.scanB hn (by simp) (by simp [AllGe, hP])).bind fun r hr =>
    (Typed.nth hr 0 _).bind fun b hb => Typed.pure ⟨ha, hb⟩

/-- `packB` reads only registers it was given, and answers registers above `m`: induction on `Col.sizes`. -/
theorem Typed.packB {m : Nat} (k : Nat) : ∀ (o : Bool) (n : Nat) (cs : Cols), m ≤ n → AllGe m (Cols.regs cs) →
    Typed m (fun r => AllGe m (Cols.regs r)) (Plan.packB o k n cs) := by
  intro o n cs hn hcs
  induction hs : Col.sizes cs using Nat.strongRecOn generalizing o n cs with
  | _ s ih =>
    unfold Plan.packB
    refine (Typed.mapM (Q := fun c => AllGe m (Col.regs c)) fun x hx => ?_).mono
      fun r hr => (Cols.regs_all (P := fun a => m ≤ a) r).2 hr
    obtain ⟨c, hc⟩ := x
    have hcr : AllGe m (Col.regs c) := (Cols.regs_all (P := fun a => m ≤ a) cs).1 hcs c hc
    have hle := Col.size_le_of_mem hc
    rcases c with ⟨p, t, e⟩ | ⟨p, mm, lo, hi, f⟩ | ⟨p, tag, x, y⟩
    · exact Typed.pure hcr
    · have hf : Col.sizes f < s := by simp [Col.size] at hle; omega
      have h1 : m ≤ mm := hcr _ (by simp [Col.regs])
      have hlo : m ≤ lo := hcr _ (by simp [Col.regs])
      have hhi : m ≤ hi := hcr _ (by simp [Col.regs])
      have hfr : AllGe m (Cols.regs f) := fun a ha => hcr a (by simp [Col.regs, ha])
      refine (Typed.cellsBoundB hn h1).bind fun _ _ => (Typed.packWidthsB hn hlo hhi).bind fun ⟨sw, w⟩ hsw =>
        (Typed.prefixB hn hsw.2).bind fun ⟨P, T⟩ hPT => ?_
      dsimp only
      have hrec : ∀ (n' l h : Nat) (g : Cols), Col.sizes g < s → m ≤ n' → m ≤ l → m ≤ h → AllGe m (Cols.regs g) →
          Typed m (fun r => ∀ a ∈ r, m ≤ a) (Plan.packB false k n' g >>= fun f' =>
            regsOf [Col.arr p n' l h f'] >>= fun L => (Pure.pure L.toArray : Bld (Array Nat))) :=
        fun n' l h g hg h1 h2 h3 hgr => (ih _ hg false n' g h1 hgr rfl).bind fun f' hf' => by
          rw [regsOf_eq, pure_bind]
          exact Typed.pure fun a ha => by
            simp only [List.mem_toArray, Cols.regs, Col.regs, List.append_nil, List.cons_append, List.nil_append,
              List.mem_cons] at ha
            rcases ha with rfl | rfl | rfl | ha
            · exact h1
            · exact h2
            · exact h3
            · exact hf' a ha
      refine (Typed.packWideB h1 hPT.2).bind fun wide hwd => (Typed.lit _).bind fun z hz =>
        (Typed.call1 (by simp [h1, hz])).bind fun d hd =>
        (Typed.ite hd (hrec _ _ _ _ hf h1 hlo hhi hfr) (Typed.ite hwd (hrec _ _ _ _ hf h1 hlo hhi hfr) ?_)).bind
        fun rs hrs => (Typed.withRegs _ _ fun a ha => hrs a (by simpa using ha)).bind fun x hx => ?_
      · refine (Typed.expandB hn hsw.2).bind fun ⟨T', G, u⟩ he => Typed.gatherB.bind fun g0 hg0 =>
          (Typed.mapB he.1 hg0 he.2.2).bind fun ix hix => (Typed.gatherCols he.1 mm f h1 hfr).bind fun g hg =>
          (Typed.cellsLayB hn hsw.2 hPT.1).bind fun ⟨lo', hi'⟩ hl => ?_
        dsimp only
        split
        · refine (Typed.mapB hn hlo hlo).bind fun big hb => (Typed.mapB hn hb hl.1).bind fun a ha =>
            (Typed.mapB hn hb hl.2).bind fun b hb' =>
            (Typed.pure (Q := fun r : Nat × Nat => m ≤ r.1 ∧ m ≤ r.2) ⟨ha, hb'⟩).bind fun y hy => ?_
          split
          · exact hrec _ _ _ _ (by omega) he.1 hy.1 hy.2 hg
          · exact Typed.throw _
        · refine (Typed.pure (Q := fun r : Nat × Nat => m ≤ r.1 ∧ m ≤ r.2) hl).bind fun y hy => ?_
          split
          · exact hrec _ _ _ _ (by omega) he.1 hy.1 hy.2 hg
          · exact Typed.throw _
      · rcases x with ⟨_ | ⟨c, _ | _⟩, rest⟩
        all_goals first
          | exact Typed.throw _
          | exact Typed.pure fun a ha => hx.1 a (by simp [Cols.regs, ha])
    · have hx : Col.sizes x < s := by simp [Col.size] at hle; omega
      have hy : Col.sizes y < s := by simp [Col.size] at hle; omega
      have ht : m ≤ tag := hcr _ (by simp [Col.regs])
      have hxr : AllGe m (Cols.regs x) := fun a ha => hcr a (by simp [Col.regs, ha])
      have hyr : AllGe m (Cols.regs y) := fun a ha => hcr a (by simp [Col.regs, ha])
      refine (ih _ hx true n x hn hxr rfl).bind fun x' hx' => (ih _ hy true n y hn hyr rfl).bind fun y' hy' =>
        Typed.pure fun a ha => ?_
      simp only [Col.regs, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at ha
      rcases ha with rfl | ha | ha
      · exact ht
      · exact hx' a ha
      · exact hy' a ha

theorem Typed.packT {m : Nat} {T : TabB} {k : Nat} (hT : AllGe m T.regs) :
    Typed m (fun U => AllGe m U.regs) (Plan.packT T k) := by
  unfold Plan.packT
  refine Typed.funT (by simpa using hT) fun Us hU => ?_
  rcases Us with _ | ⟨T1, _ | ⟨T2, Us⟩⟩ <;> try exact Typed.throw _
  have hm : AllGe m T1.regs := fun a ha => hU a (by simp [ha])
  have hn : m ≤ T1.n := hm _ (by rw [TabB.regs_eq]; simp)
  have hk : AllGe m (Cols.regs T1.key) := fun a ha => hm a (by rw [TabB.regs_eq]; simp [ha])
  have hv : AllGe m (Cols.regs T1.val) := fun a ha => hm a (by rw [TabB.regs_eq]; simp [ha])
  refine (Typed.packB k false _ _ hn hk).bind fun ck hck => (Typed.packB k false _ _ hn hv).bind fun cv hcv =>
    Typed.pure fun a ha => ?_
  simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | ha | ha
  · exact hn
  · exact hck a ha
  · exact hcv a ha

/-- **`compBlockB` is a block builder** (`BlockSpec`) of `Tab.compBlock R S ce`: `R'`, `S'` hold `R`, `S` and `c` the
    block words `ce` in `rs0`; `hk` is `compBlockB_builds`' premise at every block number. -/
theorem compBlockB_spec (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (A B C : Obj) {R : Tab A B}
    {S : Tab B C} {R' S' : TabB} {c : Nat} {ce : Enc} {rs0 : Array Val}
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hSk : ColsOf B S'.key) (hSv : ColsOf C S'.val)
    (hR : TabHolds R' R rs0) (hS : TabHolds S' S rs0) (hce : rs0[c]? = some (Reg.put ce))
    (hk : ∀ (jv : USize) (X : Tab A C), Tab.compBlock R S ce jv.toNat = .ok X → ∀ m Rk,
      colMap .first R.n ce ce .i64 .i64 [] [(.eq, jv.toUInt64)] = .ok m → R.keep m = .ok Rk →
      (∀ K sel, whereCol R.n m = .ok (K, sel) → WhereAgree R.n K m sel) ∧ CompPre A B C Rk S ∧ CompPost A B C Rk X) :
    BlockSpec I A C rs0 (fun j => Tab.compBlock R S ce j) (fun j => compBlockB R' S' c j) := by
  intro j jv Bk fg Rn kk out hE hj hb hfo hkk
  exact compBlockB_builds hc h63 A B C hRk hRv hSk hSv (mapM_extends hE hR) (mapM_extends hE hS) (hE hce) hj hb
    (hk jv Bk hb) hfo fun fg2 W Rn' ext he hf ho hsk hsv hreg =>
      hkk fg2 W Rn' ext he hf ho (ColsOf.shape A hRk hsk) (ColsOf.shape C hSv hsv) hreg

/-! ### `compBlocksB`'s two plan functions, named -/

/-- `compBlocksB`'s `blk`: block `j`, the block words read off the pseudo-table `C` (`col1`). -/
def compBlkB (C R S : TabB) (j : Nat) : Bld TabB := do
  compOneB (← keepB R (← mapWB .first R.n (← col1 C.key) (← col1 C.key) [(.eq, ← u64B j)])) S

/-- `compBlocksB`'s loop function on the block `A0`, the pseudo-table `C` and the sides `R`, `S`. -/
def compLoopBody : List TabB → Bld TabB
  | [A0, C, R, S] => do
    let one ← lit (.size 1)
    let init := (← tabsRegs [A0]).toArray.push (← lit (.size 0))
    let rs ← loop C.n init "comp: a block loop ran past its blocks" (compRoundB A0 C.n one (compBlkB C R S))
    match (← tabsAt [A0] rs.toList).1 with
    | [U] => pure U
    | _ => throw "comp: the block loop's answer is not one table"
  | _ => throw "comp: not four tables"

/-- `compBlocksB`'s function on the pseudo-table `C` and the sides `R`, `S`. -/
def compBlocksBody : List TabB → Bld TabB
  | [C, R, S] => do
    let one ← lit (.size 1)
    let A0 ← compBlkB C R S (← lit (.size 0))
    iteT (← call1 (kernel% USize.decEq) #[C.n, one]) R.key S.val (pure A0) (funT [A0, C, R, S] compLoopBody)
  | _ => throw "comp: not three tables"

theorem compBlocksB_eq (R S : TabB) (nb bid : Nat) : compBlocksB R S nb bid = (do
    guard (← call1 (kernel% USize.decLt) #[nb, ← lit (.size (2 ^ 63))]) "comp: blocks past 2^63" #[nb]
    let c ← clampB R.n bid (← call1 (kernel% USize.sub) #[nb, ← lit (.size 1)])
    funT [⟨nb, [.atom "" .i64 c], []⟩, R, S] compBlocksBody) := rfl

theorem Grows.compBlkB (C R S : TabB) (j : Nat) : Grows I (Plan.compBlkB C R S j) := by
  unfold Plan.compBlkB
  exact (Grows.col1 _).bind fun _ => (Grows.col1 _).bind fun _ => (Grows.u64B _).bind fun _ =>
    (Grows.mapWB _ _ _ _ _).bind fun _ => (Grows.keepB _ _).bind fun _ => Grows.compOneB _ _

theorem Grows.compRoundB (A0 : TabB) (Cn one : Nat) {blk : Nat → Bld TabB} (hb : ∀ j, Grows I (blk j))
    (st : Array Nat) : Grows I (Plan.compRoundB A0 Cn one blk st) := by
  unfold Plan.compRoundB
  refine (Grows.tabsAt _ _).bind fun x => ?_
  obtain ⟨Ts, js⟩ := x
  rcases Ts with _ | ⟨A, _ | ⟨A', Ts⟩⟩ <;> try exact Grows.throw _
  rcases js with _ | ⟨j, _ | ⟨j', js⟩⟩ <;> try exact Grows.throw _
  exact (Grows.call1 _ _).bind fun _ => (Grows.packT _ _).bind fun _ => (hb _).bind fun _ =>
    (Grows.unionB _ _).bind fun _ => (Grows.tabsRegs _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
    (Grows.call1 _ _).bind fun _ => Grows.pure _

theorem Grows.compLoopBody (Us : List TabB) : Grows I (Plan.compLoopBody Us) := by
  rcases Us with _ | ⟨A0, _ | ⟨C, _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try exact Grows.throw _
  unfold Plan.compLoopBody
  refine (Grows.lit _).bind fun _ => (Grows.tabsRegs _).bind fun _ => (Grows.lit _).bind fun _ =>
    (Grows.loop fun _ => Grows.compRoundB _ _ _ (fun _ => Grows.compBlkB _ _ _ _) _).bind fun _ =>
    (Grows.tabsAt _ _).bind fun x => ?_
  rcases x with ⟨_ | ⟨U, _ | _⟩, _⟩ <;> first | exact Grows.pure _ | exact Grows.throw _

theorem Grows.compBlocksBody (Us : List TabB) : Grows I (Plan.compBlocksBody Us) := by
  rcases Us with _ | ⟨C, _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩⟩ <;> try exact Grows.throw _
  unfold Plan.compBlocksBody
  exact (Grows.lit _).bind fun _ => (Grows.lit _).bind fun _ => (Grows.compBlkB _ _ _ _).bind fun _ =>
    (Grows.call1 _ _).bind fun _ => Grows.iteT (Grows.pure _) (Grows.funT fun Us => Grows.compLoopBody Us)

theorem Typed.col1 {m : Nat} {cs : Cols} (h : AllGe m (Cols.regs cs)) : Typed m (fun r => m ≤ r) (Plan.col1 cs) := by
  unfold Plan.col1; split
  · exact Typed.pure (h _ (by simp [Cols.regs, Col.regs]))
  · exact Typed.throw _

theorem Typed.compBlkB {m j : Nat} {C R S : TabB} (hC : AllGe m (Cols.regs C.key)) (hR : AllGe m R.regs)
    (hS : AllGe m S.regs) : Typed m (fun U => AllGe m U.regs) (Plan.compBlkB C R S j) := by
  have hn : m ≤ R.n := hR _ (by rw [TabB.regs_eq]; simp)
  unfold Plan.compBlkB
  exact (Typed.col1 hC).bind fun a ha => (Typed.col1 hC).bind fun b hb => (Typed.u64B (s := j)).bind fun u hu =>
    (Typed.mapWB hn ha hb (by simp [hu])).bind fun w hw => (Typed.keepB hR hw).bind fun K hK => Typed.compOneB hK hS

theorem Typed.compRoundB {m n' : Nat} {A0 : TabB} {Cn one : Nat} {blk : Nat → Bld TabB} (hn' : m ≤ n') (hCn : m ≤ Cn)
    (hone : m ≤ one) (hb : ∀ j, m ≤ j → Typed m (fun U => AllGe m U.regs) (blk j)) :
    Typed m (fun r => (∀ a ∈ r.1, m ≤ a) ∧ m ≤ r.2)
      (Plan.compRoundB A0 Cn one blk (List.range' n' (A0.regs.length + 1)).toArray) := by
  obtain ⟨L, Y0, h1, -, -, h4⟩ := tab_spec A0
  rw [tabsRegs_eq] at h1
  obtain rfl : A0.regs = L := by simpa using pure_inj h1
  obtain ⟨V, hV, hVr, -, -, -⟩ := h4 (List.range' n' A0.regs.length) [n' + A0.regs.length] (by simp)
  rw [tabsRegs_eq] at hVr
  have hVr' : V.regs = List.range' n' A0.regs.length := by simpa using pure_inj hVr
  have hVg : AllGe m V.regs := fun a ha => by rw [hVr', List.mem_range'_1] at ha; omega
  have e : (List.range' n' (A0.regs.length + 1)).toArray.toList =
      List.range' n' A0.regs.length ++ [n' + A0.regs.length] := by
    rw [List.toList_toArray, List.range'_concat, Nat.one_mul]
  unfold Plan.compRoundB
  rw [e, hV]
  simp only [pure_bind, tabsRegs_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine (Typed.call1 ?_).bind fun j1 hj1 => (Typed.packT hVg).bind fun P hP => (hb j1 hj1).bind fun B hB =>
    (Typed.unionB hP hB).bind fun U hU => (Typed.call1 ?_).bind fun d1 hd1 => (Typed.call1 ?_).bind fun d hd =>
    Typed.pure ⟨fun a ha => ?_, hd⟩
  · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false]; omega
  · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false]; omega
  · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false]; omega
  · simp only [Array.mem_push, List.mem_toArray] at ha
    rcases ha with ha | rfl
    · exact hU a ha
    · exact hj1

/-- `compLoopBody` after its two `lit`s (the round's `1` in `one`, the first block number in `z`). -/
def compLoopRest (A0 C R S : TabB) (one z : Nat) : Bld TabB := do
  let rs ← loop C.n (A0.regs.toArray.push z) "comp: a block loop ran past its blocks" (compRoundB A0 C.n one (compBlkB C R S))
  match (← tabsAt [A0] rs.toList).1 with
  | [U] => pure U
  | _ => throw "comp: the block loop's answer is not one table"

theorem compLoopBody_eq (A0 C R S : TabB) : compLoopBody [A0, C, R, S] =
    (do let one ← lit (.size 1); let z ← lit (.size 0); compLoopRest A0 C R S one z) := by
  simp only [compLoopBody, compLoopRest, tabsRegs_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, pure_bind]

theorem Typed.compLoopRest {m one z : Nat} {A0 C R S : TabB} (hA0 : AllGe m A0.regs) (hC : AllGe m C.regs)
    (hR : AllGe m R.regs) (hS : AllGe m S.regs) (hone : m ≤ one) (hz : m ≤ z) :
    Typed m (fun U => AllGe m U.regs) (Plan.compLoopRest A0 C R S one z) := by
  have hCn : m ≤ C.n := hC _ (by rw [TabB.regs_eq]; simp)
  have hCk : AllGe m (Cols.regs C.key) := fun a ha => hC a (by rw [TabB.regs_eq]; simp [ha])
  obtain ⟨L, Y0, h1, -, -, h4⟩ := tab_spec A0
  rw [tabsRegs_eq] at h1
  obtain rfl : A0.regs = L := by simpa using pure_inj h1
  unfold Plan.compLoopRest
  refine (Typed.loop (k := C.n) (fun a ha => ?_) fun n' hn' => ?_).bind fun r hr => ?_
  · simp only [Array.mem_push, List.mem_toArray] at ha
    rcases ha with ha | rfl
    · exact hA0 a ha
    · exact hz
  · simp only [Array.size_push, List.size_toArray]
    exact Typed.compRoundB hn' hCn hone fun _ _ => Typed.compBlkB hCk hR hS
  · have hl : (r.toList.take A0.regs.length).length = A0.regs.length := by
      simp only [List.length_take, Array.length_toList, hr.1, Array.size_push, List.size_toArray]; omega
    obtain ⟨V, hV, hVr, -⟩ := h4 _ (r.toList.drop A0.regs.length) hl
    rw [List.take_append_drop] at hV
    rw [hV]
    simp only [pure_bind]
    rw [tabsRegs_eq] at hVr
    refine Typed.pure fun a ha => hr.2 a ?_
    have : a ∈ r.toList.take A0.regs.length := by simpa [← pure_inj hVr] using ha
    exact Array.mem_toList_iff.1 (List.mem_of_mem_take this)

theorem Typed.compLoopBody {m : Nat} {Us : List TabB} (hU : AllGe m (Us.flatMap TabB.regs)) :
    Typed m (fun U => AllGe m U.regs) (Plan.compLoopBody Us) := by
  rcases Us with _ | ⟨A0, _ | ⟨C, _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try exact Typed.throw _
  have g : ∀ T ∈ [A0, C, R, S], AllGe m T.regs := fun T hT a ha => hU a (List.mem_flatMap.2 ⟨T, hT, ha⟩)
  rw [compLoopBody_eq]
  exact (Typed.lit _).bind fun one hone => (Typed.lit _).bind fun z hz =>
    Typed.compLoopRest (g A0 (by simp)) (g C (by simp)) (g R (by simp)) (g S (by simp)) hone hz

theorem lit_bind_run {β : Type} (v : Val) (k : Nat → Bld β) (is : Array Instr) (n : Nat) (fg : Array Fun × Array Fun × Pre) :
    (Plan.lit v >>= k).run (is, n, fg) = (k n).run (is.push (.lit v), n + 1, fg) := rfl

/-- **`compLoopBody` is never spliced**: its block holds the two `lit`s and more, so its `funT` is an `apply`
    (`Typed.funTNS`' `hns`). -/
theorem compLoopBody_ns (Us : List TabB) (n : Nat) (fg : Array Fun × Array Fun) (U : TabB)
    (s' : Array Instr × Nat × Array Fun × Array Fun × Pre)
    (h : (compLoopBody Us).run (#[], n, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, s')) :
    spliceable s'.1 = false := by
  rcases Us with _ | ⟨A0, _ | ⟨C, _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try cases h
  rw [compLoopBody_eq] at h
  simp only [lit_bind_run] at h
  obtain ⟨js, fa, e, -⟩ := Typed.compLoopRest (m := 0) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) _ _ _ _ _ _ _ (Nat.zero_le _) h
  have hs : ¬ (s'.1.size ≤ 1) := by rw [e]; simp; omega
  simp [spliceable, hs]

theorem Typed.compBlocksBody {m : Nat} {Us : List TabB} (hU : AllGe m (Us.flatMap TabB.regs)) :
    Typed m (fun U => AllGe m U.regs) (Plan.compBlocksBody Us) := by
  rcases Us with _ | ⟨C, _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩⟩ <;> try exact Typed.throw _
  have g : ∀ T ∈ [C, R, S], AllGe m T.regs := fun T hT a ha => hU a (List.mem_flatMap.2 ⟨T, hT, ha⟩)
  have hC := g C (by simp)
  have hCn : m ≤ C.n := hC _ (by rw [TabB.regs_eq]; simp)
  have hCk : AllGe m (Cols.regs C.key) := fun a ha => hC a (by rw [TabB.regs_eq]; simp [ha])
  unfold Plan.compBlocksBody
  refine (Typed.lit _).bind fun one hone => (Typed.lit _).bind fun z hz =>
    (Typed.compBlkB hCk (g R (by simp)) (g S (by simp))).bind fun A0 hA0 => (Typed.call1 ?_).bind fun d hd =>
    Typed.iteT hd (Typed.pure hA0) (Typed.funT ?_ fun Us hUs => Typed.compLoopBody hUs)
  · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false]; omega
  · intro a ha
    obtain ⟨T, hT, hTa⟩ := List.mem_flatMap.1 ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact hA0 a hTa
    · exact hC a hTa
    · exact g _ (by simp) a hTa
    · exact g _ (by simp) a hTa

/-- What a branch or function body may promise of a side's columns: they are columns of `A` (`ColsOf`, which leaves
    paths free) and the promise survives a rebuild of equal shape. `ColsOf A` itself, and equal shape to fixed columns. -/
def ColsPred (A : Obj) (Q : Cols → Prop) : Prop :=
  (∀ x, Q x → ColsOf A x) ∧ ∀ x y, Q x → Cols.shape y = Cols.shape x → Q y

theorem ColsPred.colsOf (A : Obj) : ColsPred A (ColsOf A) := ⟨fun _ h => h, fun _ _ h s => ColsOf.shape A h s⟩

theorem ColsPred.shape {A : Obj} {K : Cols} (hK : ColsOf A K) : ColsPred A (fun c => Cols.shape c = Cols.shape K) :=
  ⟨fun _ s => ColsOf.shape A hK s, fun _ _ h s => s.trans h⟩

/-- **`funT_builds` for a body that builds a table**: the parameters `Ts` read `pv` in `rs`, the body on the parameter
    tables `Us` builds (in continuation form) a table whose sides satisfy `Pk`, `Pv` holding `Y`, and `Typed` types
    what it closes over; `kk` continues on such a table holding `Y`. -/
theorem funTab_builds {A C : Obj} {Pk Pv : Cols → Prop} {Ts Us : List TabB} {b : List TabB → Bld TabB} {Y : Tab A C}
    {fg : Array Fun × Array Fun} {rs pv out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hK : ColsPred A Pk) (hV : ColsPred C Pv)
    (ha : ∀ who, (Ts.flatMap TabB.regs).toArray.mapM (reg rs who) = .ok pv)
    (hUs : tabsAt Ts (List.range' rs.size (Ts.flatMap TabB.regs).length) = Pure.pure (Us, []))
    (hfo : Ordered fg.1) (hb : ∀ Ts', Grows I (b Ts')) (hT : Typed rs.size (fun _ => True) (b Us))
    (hB : ∀ (kt : TabB → Bld (Array Nat)) (ot : Array Val), (∀ (fg2 : Array Fun × Array Fun) (W : TabB)
      (Rn : Array Val), Extends (rs ++ pv) Rn → Pk W.key → Pv W.val →
      TabHolds W Y Rn → Builds abiOf I fg2 fg2 (kt W) Rn ot) → ∃ fg', Builds abiOf I fg fg' (b Us >>= kt) (rs ++ pv) ot)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → Pk W.key → Pv W.val →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (funT Ts b >>= kk) rs out := by
  let P : TabB → Prop := fun W => Pk W.key ∧ Pv W.val
  let o : Array Val := (tabVals Y).toArray
  obtain ⟨fg1, hB'⟩ := hB (answerRegs P) o fun fg2 W Rn _ hsk hsv hW =>
    Builds.answerRegs (P := P) ⟨hsk, hsv⟩ (tabsRegs_eq _) fun _ => by simpa [o] using reads_of hW
  obtain ⟨⟨a1, ha1⟩, hb1, hB1⟩ := hB'
  obtain ⟨ctys, hcl⟩ := Typed.cloTys (fg := fg) (fg1 := fg1) (k := (Ts.flatMap TabB.regs).length) (rs := rs) hT
  refine funT_builds (P := P) (Us := Us) (ctys := ctys) (o := o) (tabsRegs_eq Ts) ha hUs (hB1 #[]) hfo hb
    (fun U body xs R rtys h _ hR hy is => hcl U body _ R rtys h hR hy is) ?_
  intro U' ⟨hpk, hpv⟩ fg2 Rr V' ys he hf ho' hRr hV'
  have hsk' := hK.1 _ hpk
  have hsv' := hV.1 _ hpv
  obtain ⟨AU, YU, u1, -, -, u4⟩ := tab_spec U'
  rw [tabsRegs_eq] at u1
  obtain rfl := (pure_inj u1).symm
  have hl : Rr.toList.length = ([U'].flatMap TabB.regs).length := by
    have h1 := mapM_ok_size (hRr "")
    simp only [o, List.size_toArray] at h1
    simp [h1, TabB.regs_length hsk' hsv' Y]
  obtain ⟨V'', f1, f2, -, f4, f5⟩ := u4 Rr.toList [] hl
  rw [List.append_nil] at f1
  obtain rfl : V' = V'' := by
    have := pure_inj (hV'.symm.trans f1); simp only [Prod.mk.injEq, List.cons.injEq, and_true] at this; exact this
  rw [tabsRegs_eq] at f2
  have f2' := pure_inj f2
  have hread := holds_of_reg (hRr "")
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at f2'
  rw [← f2'] at hread
  obtain ⟨e1', he1⟩ := he
  exact hkk fg2 V' ys ⟨a1 ++ e1', by rw [he1, ha1, Array.append_assoc]⟩ (hb1.trans (GExt.funs ⟨e1', he1⟩ hf)) ho'
    (hK.2 _ _ hpk f4) (hV.2 _ _ hpv f5) (by simpa [o] using hread)

/-- `Typed.funBOf` for a body that is never spliced: the `apply` reads `args` (any registers, also below `m`) and the
    closure, each typed by the function's parameter, so `args` need not be above `m`, and it types every `D ⊆ args`. -/
theorem TypedE.funBNS {α : Type} {m : Nat} {D : Nat → Prop} {Q : Array Nat × List Ty × α → Prop} {tys : List Ty}
    {args : List Nat} {b : List Nat → Bld (Array Nat × List Ty × α)} (hD : ∀ d, D d → d ∈ args)
    (hb : ∀ ps, (∀ p ∈ ps, m ≤ p) → ps.length = tys.length → Typed m Q (b ps))
    (hns : ∀ n (fg : Array Fun × Array Fun) x s',
      (b (List.range' n tys.length)).run (#[], n + tys.length, fg.1, fg.2, fun _ => Pure.pure none) = .ok (x, s') →
      spliceable s'.1 = false) :
    TypedE m D true (fun x : Array Nat × α => (∀ a ∈ x.1, m ≤ a) ∧ ∃ r rtys, Q (r, rtys, x.2) ∧ r.size = x.1.size)
      (Plan.funB tys args b) := by
  intro is n fs gs pre x s' hm h
  by_cases hk : args.length = tys.length
  · cases hr : (b (List.range' n tys.length)).run (#[], n + tys.length, fs, gs, fun _ => Pure.pure none) with
    | error _ => simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr,
        err_bind_eq, Functor.map, Except.map] at h
    | ok p =>
      obtain ⟨⟨r, rtys, x0⟩, body, n1, fs1, gs1, pre1⟩ := p
      have hC : spliceable body = false := hns n (fs, gs) _ _ hr
      obtain ⟨js, fa, e1, f1, l1, q2, t1⟩ :=
        hb _ (fun p hp => by simp [List.mem_range'] at hp; omega) (by simp) _ _ _ _ _ _ _ (by omega) hr
      simp only [Array.empty_append] at e1 f1 l1
      subst e1 f1
      simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
        ok_bind, -List.filter_append] at h
      obtain ⟨ctys, hty, h⟩ := bind_ok h
      simp only [Functor.map, Except.map] at h
      split at h
      · cases h
      · rename_i v hv
        obtain ⟨r', s1⟩ := v
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hcl : ctys.length = (((readsB n body.toList ++ r.toList).filter (· < n)).eraseDups).length := by
          revert hty
          cases hc : Plan.cloTys (fs ++ fa) gs1 is body n r rtys
              ((readsB n body.toList ++ r.toList).filter (· < n)).eraseDups with
          | error e => intro h; cases h
          | ok ts => intro h; cases h; exact cloTys_length hc
        have hm : ∀ a ∈ args,
            a ∈ (args ++ ((readsB n body.toList ++ r.toList).filter (· < n)).eraseDups).toArray.toList :=
          fun a h => by simp [h]
        rcases addFun_spec (fs ++ fa) _ with ⟨e2, hlt, hget⟩ | ⟨e2, e1⟩
        · rw [e2] at hv
          rw [apply_run hlt, emit_ok] at hv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hv)
          refine ⟨#[.apply _ _], fa, rfl, rfl, Nat.le_add_right _ _, ⟨fun a ha => ?_, r, rtys, q2, by simp⟩,
            fun y a ha _ => .inr ?_, fun _ a hd _ y => ?_⟩
          · simp at ha; omega
          all_goals
            first | simp only [readsB, reads, List.append_nil] at ha | have ha := hm a (hD a hd)
            obtain ⟨j, hj, hjl⟩ := idxOf?_of_mem ha
            have hjt : j < (tys ++ ctys).toArray.size := by
              simp only [List.length_append] at hjl; simp only [List.size_toArray, List.length_append]; omega
            refine ⟨((tys ++ ctys).toArray)[j], ?_⟩
            show (useTy _ a (.apply _ _) <|> none) = _
            simp only [useTy, hj, Option.bind_some, Array.getElem?_append_left hlt,
              Array.getElem?_eq_getElem hlt, hget, Option.bind_some]
            try rw [Array.getElem?_eq_getElem hjt]
            try rfl
        · rw [e2] at hv
          rw [apply_run (by rw [e1]; simp), emit_ok] at hv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hv)
          refine ⟨#[.apply _ _], fa.push _, rfl, Array.push_append, Nat.le_add_right _ _,
            ⟨fun a ha => ?_, r, rtys, q2, by simp⟩, fun y a ha _ => .inr ?_, fun _ a hd _ y => ?_⟩
          · simp at ha; omega
          all_goals
            first | simp only [readsB, reads, List.append_nil] at ha | have ha := hm a (hD a hd)
            obtain ⟨j, hj, hjl⟩ := idxOf?_of_mem ha
            have hjt : j < (tys ++ ctys).toArray.size := by
              simp only [List.length_append] at hjl; simp only [List.size_toArray, List.length_append]; omega
            refine ⟨((tys ++ ctys).toArray)[j], ?_⟩
            show (useTy _ a (.apply _ _) <|> none) = _
            simp only [useTy, hj, Option.bind_some, e1]
            rw [Array.getElem?_append_left (by simp), Array.getElem?_push_size, Option.bind_some]
            try rw [Array.getElem?_eq_getElem hjt]
            try rfl
  · simp [Plan.funB, StateT.run_bind, StateT.run_get, hk, throwThe, MonadExceptOf.throw, MonadExcept.throw,
      err_bind_eq, Functor.map, Except.map] at h

theorem Typed.funBNS {α : Type} {m : Nat} {Q : Array Nat × List Ty × α → Prop} {tys : List Ty}
    {args : List Nat} {b : List Nat → Bld (Array Nat × List Ty × α)}
    (hb : ∀ ps, (∀ p ∈ ps, m ≤ p) → ps.length = tys.length → Typed m Q (b ps))
    (hns : ∀ n (fg : Array Fun × Array Fun) x s',
      (b (List.range' n tys.length)).run (#[], n + tys.length, fg.1, fg.2, fun _ => Pure.pure none) = .ok (x, s') →
      spliceable s'.1 = false) :
    Typed m (fun x : Array Nat × α => (∀ a ∈ x.1, m ≤ a) ∧ ∃ r rtys, Q (r, rtys, x.2) ∧ r.size = x.1.size)
      (Plan.funB tys args b) :=
  (TypedE.funBNS (D := fun _ => False) (fun _ h => h.elim) hb hns).typed

/-- `Typed.funT` for a body that is never spliced (`TypedE.funBNS`): the tables `Ts` may lie below `m`, as an `iteT`
    branch's `funT []` closes over the tables of the enclosing function; it types every `D` register of `Ts`. -/
theorem TypedE.funTNS {m : Nat} {D : Nat → Prop} {Ts : List TabB} {b : List TabB → Bld TabB}
    (hD : ∀ d, D d → d ∈ Ts.flatMap TabB.regs)
    (hb : ∀ Us, AllGe m (Us.flatMap TabB.regs) → Typed m (fun _ => True) (b Us))
    (hns : ∀ Us n (fg : Array Fun × Array Fun) U s',
      (b Us).run (#[], n, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, s') →
      spliceable s'.1 = false) :
    TypedE m D true (fun V => AllGe m V.regs) (Plan.funT Ts b) := by
  obtain ⟨A, Y, h1, h2, h3, -⟩ := tabs_spec Ts
  obtain rfl : A = Ts.flatMap TabB.regs := pure_inj (h1.symm.trans (tabsRegs_eq Ts))
  unfold Plan.funT
  rw [h2, h1]
  simp only [pure_bind]
  refine (TypedE.funBNS (Q := fun x => x.2.2.regs = x.1.toList) hD (fun ps hps hlen => ?_) ?_).bindT
    fun x hx => Typed.toE ?_
  · obtain ⟨Us, hat, hUs⟩ := tabsAt_regs (Ts := Ts) (ps := ps) (hlen.trans h3.symm)
    rw [hat]
    simp only [pure_bind]
    refine (hb Us (by rw [hUs]; exact hps)).bind fun U _ => ?_
    obtain ⟨A1, Y1, g1, g2, -⟩ := tab_spec U
    obtain rfl : A1 = U.regs := by simpa using pure_inj (g1.symm.trans (tabsRegs_eq [U]))
    rw [g1, g2]
    simp only [pure_bind]
    exact Typed.pure (by simp)
  · intro n fg x s' h
    obtain ⟨Us, hat, -⟩ := tabsAt_regs (Ts := Ts) (ps := List.range' n Y.flatten.length) (by simp [h3])
    simp only [hat, pure_bind, StateT.run_bind] at h
    rcases hU : (b Us).run (#[], n + Y.flatten.length, fg.1, fg.2, fun _ => Pure.pure none) with e | ⟨U, s1⟩
    · rw [hU] at h; cases h
    · rw [hU, ok_bind] at h
      obtain ⟨A1, Y1, g1, g2, -⟩ := tab_spec U
      simp only [g1, g2, pure_bind, StateT.run_pure] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact hns Us _ fg U s1 hU
  · rcases x with ⟨rs, U⟩
    obtain ⟨hrs, r, rtys, hr, hsz⟩ := hx
    simp only at hrs hr hsz
    obtain ⟨Us, hat, hUs⟩ := tabsAt_regs (Ts := [U]) (ps := rs.toList) (by simp [hr, hsz])
    dsimp only
    rw [hat]
    simp only [pure_bind]
    rcases Us with _ | ⟨V, _ | ⟨W, Vs⟩⟩
    · exact Typed.throw _
    · refine Typed.pure fun a ha => hrs a ?_
      have : V.regs = rs.toList := by simpa using hUs
      rw [this] at ha; simpa using ha
    · exact Typed.throw _

theorem Typed.funTNS {m : Nat} {Ts : List TabB} {b : List TabB → Bld TabB}
    (hb : ∀ Us, AllGe m (Us.flatMap TabB.regs) → Typed m (fun _ => True) (b Us))
    (hns : ∀ Us n (fg : Array Fun × Array Fun) U s',
      (b Us).run (#[], n, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, s') →
      spliceable s'.1 = false) :
    Typed m (fun V => AllGe m V.regs) (Plan.funT Ts b) :=
  (TypedE.funTNS (D := fun _ => False) (fun _ h => h.elim) hb hns).typed

/-! ### The loop function builds `compBlocks`' fold -/

/-- On a pseudo-table of one atom column `cr`, `compBlkB` is `compBlockB` of the words in `cr`. -/
theorem compBlkB_atom (cn cr : Nat) (p : String) (t : QAtomicType) (cvs : Cols) (R S : TabB) :
    compBlkB ⟨cn, [.atom p t cr], cvs⟩ R S = compBlockB R S cr := by
  funext j; simp only [compBlkB, compBlockB, col1, pure_bind]

/-- **The loop function's body builds `compBlocks`' fold** for `nb ≥ 2` blocks: `A1` holds the block `X0`, the
    pseudo-table's count register `cn` the block count `nb` and its column `cr` the clamped words `ce`, `R1`, `S1` hold
    `R`, `S`; where the fold over the blocks `1 … nb - 1` answers `Yf` from `X0`, `kk` continues on a table of `A1`'s
    shape holding `Yf` (in the continuation form `iteFlat_builds` and `funT_builds` read). -/
theorem compLoopBody_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (A B C : Obj) {R : Tab A B}
    {S : Tab B C} {X0 Yf : Tab A C} {A1 R1 S1 : TabB} {cn cr : Nat} {p : String} {t : QAtomicType} {cvs : Cols}
    {ce : Enc} {nb : USize} {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hP : TabSpecWF I A C Tab.pack (fun T => packT T)) (hRW : R.WF) (hSW : S.WF) (hX0 : X0.WF)
    (hAk : ColsOf A A1.key) (hAv : ColsOf C A1.val) (hRk : ColsOf A R1.key) (hRv : ColsOf B R1.val)
    (hSk : ColsOf B S1.key) (hSv : ColsOf C S1.val) (hA : TabHolds A1 X0 rs) (hR : TabHolds R1 R rs)
    (hS : TabHolds S1 S rs) (hcn : rs[cn]? = some (.size nb)) (hce : rs[cr]? = some (Reg.put ce))
    (h2 : 2 ≤ nb.toNat) (hnb : nb.toNat < 2 ^ 63)
    (hk : ∀ (jv : USize) (X : Tab A C), Tab.compBlock R S ce jv.toNat = .ok X → ∀ m Rk,
      colMap .first R.n ce ce .i64 .i64 [] [(.eq, jv.toUInt64)] = .ok m → R.keep m = .ok Rk →
      (∀ K sel, whereCol R.n m = .ok (K, sel) → WhereAgree R.n K m sel) ∧ CompPre A B C Rk S ∧ CompPost A B C Rk X)
    (hY : (List.range (nb.toNat - 1)).foldlM (fun acc j => do (← acc.pack).union (← Tab.compBlock R S ce (j + 1))) X0 =
      .ok Yf)
    (hU : ∀ i acc Y Bk, i + 1 < nb.toNat →
      (List.range i).foldlM (fun acc j => do (← acc.pack).union (← Tab.compBlock R S ce (j + 1))) X0 = .ok acc →
      acc.pack = .ok Y → Tab.compBlock R S ce (i + 1) = .ok Bk → UnionPre Y Bk) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn →
      Cols.shape W.key = Cols.shape A1.key → Cols.shape W.val = Cols.shape A1.val → TabHolds W Yf Rn →
      Builds abiOf I fg2 fg2 (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (compLoopBody [A1, ⟨cn, [.atom p t cr], cvs⟩, R1, S1] >>= kk) rs out := by
  obtain ⟨L, Y0, h1, -, -, h4⟩ := tab_spec A1
  have hL : L = A1.regs := by rw [tabsRegs_eq] at h1; simpa using (pure_inj h1).symm
  subst hL
  have hl : A1.regs.length = (tabVals X0).length := mapM_get_length hA
  simp only [compLoopBody, compBlkB_atom, tabsRegs_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, bind_assoc,
    pure_bind]
  refine litE fun one R0 hone m0 => litE fun z R2 hz m1 => ?_
  have hE : Extends rs R2 := fun h => m1 (m0 h)
  have hi : (A1.regs.toArray.push z).mapM (reg R2 "loop") = .ok (tabVals X0 ++ [Val.size 0]).toArray := by
    rw [show A1.regs.toArray.push z = (A1.regs ++ [z]).toArray by simp]
    exact reads_of (by rw [List.mapM_append, mapM_extends hE hA]; simp [hz])
  have hB := @compBlockB_spec I _ hc h63 A B C _ _ _ _ _ _ _ hRk hRv hSk hSv (mapM_extends hE hR) (mapM_extends hE hS) (hE hce) hk
  obtain ⟨fg1, i, hL⟩ := compLoop_builds (msg := "comp: a block loop ran past its blocks") hc h63 hP hB hAk hAv
    (hE hcn) (m1 hone) hfo hX0 (fun _ _ _ h => Tab.compBlock_wf h hRW hSW) (by simp) hi h2 hnb hY hU
  refine ⟨fg1, Builds.bind hL fun r xs hr => ?_⟩
  have hrr := holds_of_reg (hr "")
  have hlr : (r.toList.take A1.regs.length).length = A1.regs.length := by
    have := mapM_ok_size (hr ""); simp only [List.size_toArray, List.length_append, List.length_singleton] at this
    have := TabB.regs_length hAk hAv Yf; simp only [List.length_take, Array.length_toList]; omega
  obtain ⟨V, hV, hVr, -, hVk, hVv⟩ := h4 _ (r.toList.drop A1.regs.length) hlr
  rw [List.take_append_drop] at hV
  rw [hV]
  simp only [pure_bind]
  rw [tabsRegs_eq] at hVr
  have hVr' : V.regs = r.toList.take A1.regs.length := by simpa using pure_inj hVr
  rw [← List.take_append_drop A1.regs.length r.toList] at hrr
  obtain ⟨hY1, -⟩ := mapM_split (by rw [hlr, TabB.regs_length hAk hAv Yf]) hrr
  exact hkk fg1 V (R2 ++ xs) (fun h => get_app (hE h)) hVk hVv (by unfold TabHolds; rw [hVr']; exact hY1)

/-! ### `compBlocksB` builds `Tab.compBlocks` -/

/-- `USize.decEq` of two registers holding the sizes `x`, `y` answers the bit `x = y`, the functions free to grow
    after it (`decEq_builds` fixes them). -/
theorem decEq_buildsE {fg : Array Fun × Array Fun} {rs : Array Val} {a b : Nat} {x y : USize}
    (ha : rs[a]? = some (.size x)) (hb : rs[b]? = some (.size y)) {c : Nat → Bld (Array Nat)} {out : Array Val}
    (hc : ∀ (r : Nat) (R : Array Val), R[r]? = some (.bit (decide (x = y))) → Extends rs R →
      ∃ fg', Builds abiOf I fg fg' (c r) R out) :
    ∃ fg', Builds abiOf I fg fg' (call1 (kernel% USize.decEq) #[a, b] >>= c) rs out := by
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  exact call1E (vs := #[.size x, .size y]) (v := .bit (decide (x = y))) (by abiK) rfl
    (reads_of (l := [a, b]) (vs := [.size x, .size y]) (by simp [ha, hb])) (by simp [arg, hsz, Out.out]; rfl) rfl hc

/-- The tables `Ts` read from consecutive registers from `s`, the registers `rest` after them left: tables of `Ts`'
    shapes whose registers are those, in order (`tabsAt_two` at any number of tables). -/
theorem tabsAt_range (Ts : List TabB) (s : Nat) (rest : List Nat) : ∃ Us,
    tabsAt Ts (List.range' s (Ts.flatMap TabB.regs).length ++ rest) = Pure.pure (Us, rest) ∧
    Us.map (fun U => (Cols.shape U.key, Cols.shape U.val)) = Ts.map (fun T => (Cols.shape T.key, Cols.shape T.val)) ∧
    Us.flatMap TabB.regs = List.range' s (Ts.flatMap TabB.regs).length := by
  induction hn : Ts.length generalizing Ts rest with
  | zero =>
    obtain rfl : Ts = [] := List.length_eq_zero_iff.1 hn
    exact ⟨[], by simp [tabsAt], rfl, rfl⟩
  | succ k ih =>
    obtain rfl | ⟨Ts, T, rfl⟩ := List.eq_nil_or_concat Ts
    · simp at hn
    rw [List.concat_eq_append] at hn ⊢
    obtain ⟨A1, Y1, t1, -, -, t4⟩ := tab_spec T
    rw [tabsRegs_eq] at t1
    obtain rfl := pure_inj t1
    obtain ⟨V, v1, v2, -, v4, v5⟩ := t4 (List.range' (s + (Ts.flatMap TabB.regs).length) T.regs.length) rest (by simp)
    obtain ⟨Us, e1, e2, e3⟩ := ih Ts (List.range' (s + (Ts.flatMap TabB.regs).length) T.regs.length ++ rest)
      (by simpa using hn)
    have hV : V.regs = List.range' (s + (Ts.flatMap TabB.regs).length) T.regs.length := by
      rw [tabsRegs_eq] at v2; simpa using pure_inj v2
    have hl : ((Ts ++ [T]).flatMap TabB.regs).length = (Ts.flatMap TabB.regs).length + T.regs.length := by simp
    refine ⟨Us ++ [V], ?_, by simp [e2, v4, v5], ?_⟩
    · rw [tabsAt_append, hl, ← List.range'_append_1, List.append_assoc, e1]
      simp only [pure_bind]; rw [v1]; rfl
    · rw [List.flatMap_append, e3, hl, ← List.range'_append_1]; simp [hV]

/-- `funTab_builds` at no parameter tables: an `iteT` branch's `funT []`. -/
theorem funTab0_builds {A C : Obj} {b : List TabB → Bld TabB} {Y : Tab A C}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hfo : Ordered fg.1) (hb : ∀ Ts', Grows I (b Ts'))
    (hT : Typed rs.size (fun _ => True) (b []))
    (hB : ∀ (kt : TabB → Bld (Array Nat)) (ot : Array Val), (∀ (fg2 : Array Fun × Array Fun) (W : TabB)
      (Rn : Array Val), Extends rs Rn → ColsOf A W.key → ColsOf C W.val →
      TabHolds W Y Rn → Builds abiOf I fg2 fg2 (kt W) Rn ot) → ∃ fg', Builds abiOf I fg fg' (b [] >>= kt) rs ot)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf A W.key → ColsOf C W.val →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (funT [] b >>= kk) rs out := by
  have e : rs ++ (#[] : Array Val) = rs := Array.append_empty
  exact funTab_builds (Us := []) (pv := #[]) (.colsOf A) (.colsOf C) (fun _ => by simp; rfl) rfl hfo hb hT
    (by simp only [e]; exact hB) hkk

/-- **G2**: the loop branch of `compBlocksBody`'s `iteT` (on the pseudo-table `C`, the sides `R`, `S` and a block `A0` of
    their shapes) runs. At one block it is the untaken branch, which `ite` builds all the same; `compFromWithB_builds`
    discharges it by `CompLoopRuns.of_runs` of `Runs.compLoopBodyOf`. -/
def CompLoopRuns (I : Array Fun × Array Fun → Prop) (C R S : TabB) : Prop := ∀ (A0 : TabB) (c n : Nat) (fg1 : Array Fun × Array Fun),
  Cols.shape A0.key = Cols.shape R.key → Cols.shape A0.val = Cols.shape S.val → ∃ re je n' fg2,
    (iteFlat c R.key S.val (Cols.regs (R.key ++ S.val)).length (funT [] fun _ => funT [A0, C, R, S] compLoopBody)).run
      (#[], n, fg1.1, fg1.2, fun _ => Pure.pure none) = .ok (re, je, n', fg2.1, fg2.2, fun _ => Pure.pure none) ∧
      (∃ a, fg2.1 = fg1.1 ++ a) ∧ GExt I fg1 fg2

/-- **`compBlocksBody` builds `compBlocks`' answer** on the pseudo-table `⟨cn, [.atom p t cr], []⟩` (the count `nb`,
    the clamped block words `ce`) and the sides `R1`, `S1` holding `R`, `S`: block 0 is `X0`, and the fold over the
    blocks `1 … nb - 1` answers `Yf` from it. At `nb = 1` the untaken loop branch runs (`he`, G2). -/
theorem compBlocksBody_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (A B C : Obj) {R : Tab A B}
    {S : Tab B C} {X0 Yf : Tab A C} {R1 S1 : TabB} {cn cr : Nat} {p : String} {t : QAtomicType} {ce : Enc}
    {nb : USize} {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hP : TabSpecWF I A C Tab.pack (fun T => packT T)) (hRW : R.WF) (hSW : S.WF)
    (hRk : ColsOf A R1.key) (hRv : ColsOf B R1.val) (hSk : ColsOf B S1.key) (hSv : ColsOf C S1.val)
    (hR : TabHolds R1 R rs) (hS : TabHolds S1 S rs) (hcn : rs[cn]? = some (.size nb))
    (hce : rs[cr]? = some (Reg.put ce)) (h1 : 1 ≤ nb.toNat) (hnb : nb.toNat < 2 ^ 63)
    (hk : ∀ (jv : USize) (X : Tab A C), Tab.compBlock R S ce jv.toNat = .ok X → ∀ m Rk,
      colMap .first R.n ce ce .i64 .i64 [] [(.eq, jv.toUInt64)] = .ok m → R.keep m = .ok Rk →
      (∀ K sel, whereCol R.n m = .ok (K, sel) → WhereAgree R.n K m sel) ∧ CompPre A B C Rk S ∧ CompPost A B C Rk X)
    (h0 : Tab.compBlock R S ce 0 = .ok X0)
    (hY : (List.range (nb.toNat - 1)).foldlM (fun acc j => do (← acc.pack).union (← Tab.compBlock R S ce (j + 1))) X0 =
      .ok Yf)
    (hU : ∀ i acc Y Bk, i + 1 < nb.toNat →
      (List.range i).foldlM (fun acc j => do (← acc.pack).union (← Tab.compBlock R S ce (j + 1))) X0 = .ok acc →
      acc.pack = .ok Y → Tab.compBlock R S ce (i + 1) = .ok Bk → UnionPre Y Bk)
    (he : nb.toNat = 1 → CompLoopRuns I ⟨cn, [.atom p t cr], []⟩ R1 S1) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn →
      Cols.shape W.key = Cols.shape R1.key → Cols.shape W.val = Cols.shape S1.val → TabHolds W Yf Rn →
      Builds abiOf I fg2 fg2 (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (compBlocksBody [⟨cn, [.atom p t cr], []⟩, R1, S1] >>= kk) rs out := by
  simp only [compBlocksBody, compBlkB_atom, bind_assoc]
  refine litE fun one R0 hone m0 => litE fun z R2 hz m1 => ?_
  have hE : Extends rs R2 := fun h => m1 (m0 h)
  have h0' : Tab.compBlock R S ce (0 : USize).toNat = .ok X0 := by simpa using h0
  refine compBlockB_builds hc h63 A B C hRk hRv hSk hSv (mapM_extends hE hR) (mapM_extends hE hS) (hE hce) hz h0'
    (hk 0 X0 h0') hfo fun fg2 W R3 ext3 _ _ ho3 hWk hWv hW => ?_
  refine decEq_buildsE (ext3 (hE hcn)) (ext3 (m1 hone)) fun d R4 hd m4 => ?_
  have hE4 : Extends rs R4 := fun h => m4 (ext3 (hE h))
  have hW4 : TabHolds W X0 R4 := mapM_extends m4 hW
  have hkk' : ∀ {T : Tab A C}, T = Yf → ∀ (fg5 : Array Fun × Array Fun) (U : TabB) (ys : Array Val),
      (∃ a, fg5.1 = fg2.1 ++ a) → GExt I fg2 fg5 → Cols.shape U.key = Cols.shape R1.key →
      Cols.shape U.val = Cols.shape S1.val →
      U.regs.mapM (fun i => (R4 ++ ys)[i]?) = some (.size T.n :: (T.key.regVals ++ T.val.regVals)) →
      ∃ fg', Builds abiOf I fg5 fg' (kk U) (R4 ++ ys) out := by
    rintro T rfl fg5 U ys _ _ hUk hUv hU
    exact ⟨fg5, hkk fg5 U (R4 ++ ys) (fun h => get_app (hE4 h)) hUk hUv hU⟩
  -- the `then` branch `pure A0`, block 0 (`funT []` of it)
  have ht : ∀ (kt : TabB → Bld (Array Nat)) (ot : Array Val), (∀ (fg5 : Array Fun × Array Fun) (U : TabB)
      (Rn : Array Val), Extends R4 Rn → ColsOf A U.key → ColsOf C U.val →
      U.regs.mapM (fun i => Rn[i]?) = some (.size X0.n :: (X0.key.regVals ++ X0.val.regVals)) →
      Builds abiOf I fg5 fg5 (kt U) Rn ot) →
      ∃ fg', Builds abiOf I fg2 fg' (funT [] (fun _ => Pure.pure W) >>= kt) R4 ot := fun kt ot hc' =>
    funTab0_builds (Y := X0) ho3 (fun _ => Grows.pure _) (Typed.pure trivial)
      (fun kt' ot' h' => ⟨fg2, by
        rw [pure_bind]; exact h' fg2 W R4 (fun h => h) (ColsOf.shape A hRk hWk) (ColsOf.shape C hSv hWv) hW4⟩)
      fun fg5 U ys _ _ _ s1 s2 h => ⟨fg5, hc' fg5 U (R4 ++ ys) (fun h => get_app h) s1 s2 h⟩
  by_cases h1' : nb.toNat = 1
  · have hn1 : nb = 1 := USize.toNat_inj.1 (by simpa using h1')
    have hY0 : X0 = Yf := by
      rw [h1'] at hY; exact Except.ok.inj hY
    refine iteT_true_builds (T := X0) hRk hSv (by simpa [hn1] using hd) ht (fun fg1 _ _ => he h1' W d R4.size fg1 hWk hWv)
      (hkk' hY0)
  · have h2 : 2 ≤ nb.toNat := by omega
    have hd' : R4[d]? = some (.bit false) := by
      have : nb ≠ 1 := fun h => h1' (by simp [h])
      simpa [this] using hd
    obtain ⟨fgt, hBt⟩ := iteFlat_builds (c := d) hRk hSv ht
    have hot : Ordered fgt.1 := Builds.ordered hBt (Grows.iteFlat (I := I) (Grows.funT fun _ => Grows.pure _)) ho3
    obtain ⟨hf1, hg1, hat⟩ := hBt
    obtain ⟨js, xs, r, hr, -, -⟩ := hat #[]
    refine iteT_false_builds (T := Yf) hRk hSv hd' hr ⟨hf1, hg1⟩ (fun kt ot hc' => ?_) (hkk' rfl)
    -- the `else` branch: `funT []` of the loop function's `funT` over `[A0, C, R, S]`
    refine funTab0_builds (Y := Yf) hot (fun _ => Grows.funT fun Us => Grows.compLoopBody Us)
      ((Typed.funTNS (fun Us hU => (Typed.compLoopBody hU).mono fun _ _ => trivial) compLoopBody_ns).mono
        fun _ _ => trivial) (fun kt' ot' h' => ?_)
      fun fg5 U ys _ _ _ s1 s2 h => ⟨fg5, hc' fg5 U (R4 ++ ys) (fun h => get_app h) s1 s2 h⟩
    obtain ⟨Us, hUs, hsh, hreg⟩ := tabsAt_range [W, ⟨cn, [.atom p t cr], []⟩, R1, S1] R4.size []
    rw [List.append_nil] at hUs
    have hpv : ([W, ⟨cn, [.atom p t cr], []⟩, R1, S1].flatMap TabB.regs).mapM (fun i => R4[i]?) =
        some (tabVals X0 ++ ([.size nb, Reg.put ce] ++ (tabVals R ++ tabVals S))) := by
      unfold TabHolds at hW4
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mapM_append, List.mapM_append, List.mapM_append, hW4, mapM_extends hE4 hR,
        mapM_extends hE4 hS]
      simp [TabB.regs, Cols.regs, Col.regs, hE4 hcn, hE4 hce]
    have hall := mapM_range_append R4 (tabVals X0 ++ ([.size nb, Reg.put ce] ++ (tabVals R ++ tabVals S)))
    rw [← mapM_get_length hpv, ← hreg] at hall
    have hge : AllGe R4.size (Us.flatMap TabB.regs) := fun a ha => by
      rw [hreg] at ha; exact (List.mem_range'_1.1 ha).1
    obtain ⟨U1, U2, U3, U4, rfl⟩ : ∃ U1 U2 U3 U4, Us = [U1, U2, U3, U4] := by
      have hl : Us.length = 4 := by simpa using congrArg List.length hsh
      rcases Us with _ | ⟨U1, _ | ⟨U2, _ | ⟨U3, _ | ⟨U4, _ | ⟨U5, Us⟩⟩⟩⟩⟩ <;> simp at hl
      exact ⟨U1, U2, U3, U4, rfl⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hsh
    obtain ⟨⟨s1k, s1v⟩, ⟨s2k, s2v⟩, ⟨s3k, s3v⟩, ⟨s4k, s4v⟩⟩ := hsh
    obtain ⟨n2, k2, v2⟩ := U2
    obtain ⟨c2, rfl, hc2⟩ := Cols.shape_singleton s2k
    obtain rfl : v2 = [] := by cases v2 with | nil => rfl | cons _ _ => simp [Cols.shape] at s2v
    obtain ⟨p2, t2, e2, rfl⟩ : ∃ p2 t2 e2, c2 = .atom p2 t2 e2 := by
      cases c2 with
      | atom p2 t2 e2 => exact ⟨p2, t2, e2, rfl⟩
      | arr => simp [Col.shape] at hc2
      | sum => simp [Col.shape] at hc2
    have hA1k : ColsOf A U1.key := ColsOf.shape A hRk (s1k.trans hWk)
    have hA1v : ColsOf C U1.val := ColsOf.shape C hSv (s1v.trans hWv)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hall
    obtain ⟨hU1, hall⟩ := mapM_split (by rw [TabB.regs_length hA1k hA1v X0]) hall
    obtain ⟨hU2, hall⟩ := mapM_split (by simp [TabB.regs, Cols.regs, Col.regs]) hall
    obtain ⟨hU3, hU4⟩ := mapM_split (by rw [TabB.regs_length (ColsOf.shape A hRk s3k) (ColsOf.shape B hRv s3v) R]) hall
    have hU2' : [n2, e2].mapM (fun i => (R4 ++ (tabVals X0 ++ ([.size nb, Reg.put ce] ++
        (tabVals R ++ tabVals S))).toArray)[i]?) = some [.size nb, Reg.put ce] := hU2
    obtain ⟨hcn', hU2''⟩ := mapM_get_cons hU2'
    refine funTab_builds (.colsOf A) (.colsOf C) (fun _ => reads_of hpv) hUs hot
      (fun Ts => Grows.compLoopBody Ts) ((Typed.compLoopBody hge).mono fun _ _ => trivial) (fun kt2 ot2 h2' => ?_)
      fun fg6 U ys _ _ _ s1 s2 h => ⟨fg6, h' fg6 U (R4 ++ ys) (fun h => get_app h) s1 s2 h⟩
    exact compLoopBody_builds hc h63 A B C hP hRW hSW (Tab.compBlock_wf h0 hRW hSW) hA1k hA1v (ColsOf.shape A hRk s3k) (ColsOf.shape B hRv s3v)
      (ColsOf.shape B hSk s4k) (ColsOf.shape C hSv s4v) hU1 hU3 hU4 hcn' (mapM_get_cons hU2'').1 h2 hnb hk hY hU
      hot fun fg6 U Rn ext s1 s2 h => h2' fg6 U Rn ext (ColsOf.shape A hA1k s1) (ColsOf.shape C hA1v s2) h

theorem Free.clampB (n x c : Nat) : Free (Plan.clampB n x c) := by
  unfold Plan.clampB u64B
  exact (Free.lit _).bind fun _ => (Free.call1 _ _).bind fun _ => Free.mapWB _ _ _ _ _

/-- **`compBlocksB` builds `Tab.compBlocks`**: `R'`, `S'` hold `R`, `S` in `rs`, the register `nb` the block count
    `nv ≥ 1` and `bid` the block words `X`. `hk`, `hU` are `compBlocksBody_builds`' premises at the clamped words `Y`, `he`
    its G2 at the parameter tables; `kk` continues on a table of `R'`'s key and `S'`'s value shape holding `T`. -/
theorem compBlocksB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (A B C : Obj) {R : Tab A B}
    {S : Tab B C} {T : Tab A C} {R' S' : TabB} {nb bid : Nat} {nv : USize} {X : Arr .i64 R.n}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hP : TabSpecWF I A C Tab.pack (fun T => packT T)) (hRW : R.WF) (hSW : S.WF)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hSk : ColsOf B S'.key) (hSv : ColsOf C S'.val)
    (hR : TabHolds R' R rs) (hS : TabHolds S' S rs) (hnb : rs[nb]? = some (.size nv))
    (hbid : rs[bid]? = some (Reg.put X.enc)) (hpos : 0 < nv.toNat) (hT : Tab.compBlocks R S nv.toNat X = .ok T)
    (hk : ∀ Y : Arr .i64 R.n, X.clampShift (nv.toNat - 1).toUInt64 0 = .ok Y → ∀ (jv : USize) (Xb : Tab A C),
      Tab.compBlock R S Y.enc jv.toNat = .ok Xb → ∀ m Rk,
      colMap .first R.n Y.enc Y.enc .i64 .i64 [] [(.eq, jv.toUInt64)] = .ok m → R.keep m = .ok Rk →
      (∀ K sel, whereCol R.n m = .ok (K, sel) → WhereAgree R.n K m sel) ∧ CompPre A B C Rk S ∧ CompPost A B C Rk Xb)
    (hU : ∀ Y : Arr .i64 R.n, X.clampShift (nv.toNat - 1).toUInt64 0 = .ok Y → ∀ X0,
      Tab.compBlock R S Y.enc 0 = .ok X0 → ∀ i acc Yb Bk, i + 1 < nv.toNat →
      (List.range i).foldlM (fun acc j => do (← acc.pack).union (← Tab.compBlock R S Y.enc (j + 1))) X0 = .ok acc →
      acc.pack = .ok Yb → Tab.compBlock R S Y.enc (i + 1) = .ok Bk → UnionPre Yb Bk)
    (he : nv.toNat = 1 → ∀ (cn cr : Nat) (R1 S1 : TabB), Cols.shape R1.key = Cols.shape R'.key →
      Cols.shape R1.val = Cols.shape R'.val → Cols.shape S1.key = Cols.shape S'.key →
      Cols.shape S1.val = Cols.shape S'.val → CompLoopRuns I ⟨cn, [.atom "" .i64 cr], []⟩ R1 S1)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → Cols.shape W.key = Cols.shape R'.key → Cols.shape W.val = Cols.shape S'.val →
      TabHolds W T Rn → ∃ fg', Builds abiOf I fg2 fg' (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (compBlocksB R' S' nb bid >>= kk) rs out := by
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  have hRn : rs[R'.n]? = some (.size R.n) := (mapM_get_cons (l := Cols.regs (R'.key ++ R'.val)) hR).1
  unfold Tab.compBlocks at hT
  have hlt : nv.toNat < 2 ^ 63 := Nat.lt_of_not_le fun h => by
    simp only [if_pos h] at hT
    first | cases hT | exact Except.noConfusion hT | simp at hT
  simp only [if_neg (show ¬ 2 ^ 63 ≤ nv.toNat by omega), pure_bind] at hT
  obtain ⟨Y, hY, hT⟩ := except_bind_ok hT
  obtain ⟨X0, h0, hT⟩ := except_bind_ok hT
  rw [← Array.foldlM_toList, Array.toList_range] at hT
  have hlt' : nv < 2 ^ 63 := by rw [USize.lt_iff_toNat_lt, h63]; exact hlt
  have hle1 : (1 : USize) ≤ nv := USize.le_iff_toNat_le.2 (by simp; omega)
  have hcl : Arr.clampShift (nv - 1).toUInt64 0 X = .ok Y := by
    have e : (nv - 1).toNat = nv.toNat - 1 := by rw [USize.toNat_sub_of_le _ _ hle1]; simp
    rw [show (nv - 1).toUInt64 = (nv.toNat - 1).toUInt64 from
      UInt64.toNat.inj (by rw [USize.toNat_toUInt64, e, UInt64.toNat_ofNat']; omega)]
    exact hY
  rw [compBlocksB_eq]
  simp only [bind_assoc]
  refine litE fun l R0 hl m0 => ?_
  refine call1E (v := .bit (decide (nv < 2 ^ 63))) (by abiK) rfl (reads_of (l := [nb, l])
    (vs := [.size nv, .size (2 ^ 63)]) (by simp [m0 hnb, hl])) (by simp [arg, hsz, Out.out]; rfl) rfl
    fun g R1 hg m1 => ?_
  refine Builds.guardE (by simpa [hlt'] using hg) ?_
  refine litE fun o R2 ho m2 => ?_
  refine call1E (v := .size (nv - 1)) (by abiK) rfl (reads_of (l := [nb, o]) (vs := [.size nv, .size 1])
    (by simp [m2 (m1 (m0 hnb)), ho])) (by simp [arg, hsz, Out.out]; rfl) rfl fun s R3 hs m3 => ?_
  have hE3 : Extends rs R3 := fun h => m3 (m2 (m1 (m0 h)))
  refine Builds.bind1F (Free.clampB _ _ _) (clampB_builds (hE3 hRn) (hE3 hbid) hs hcl) fun c R4 hc4 m4 => ?_
  have hE4 : Extends rs R4 := fun h => m4 (hE3 h)
  have hpv : ([⟨nb, [.atom "" .i64 c], []⟩, R', S'].flatMap TabB.regs).mapM (fun i => R4[i]?) =
      some ([.size nv, Reg.put Y.enc] ++ (tabVals R ++ tabVals S)) := by
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mapM_append,
      List.mapM_append, mapM_extends hE4 hR, mapM_extends hE4 hS]
    simp [TabB.regs, Cols.regs, Col.regs, hE4 hnb, hc4]
  obtain ⟨Us, hUs, hsh, hreg⟩ := tabsAt_range [⟨nb, [.atom "" .i64 c], []⟩, R', S'] R4.size []
  rw [List.append_nil] at hUs
  have hall := mapM_range_append R4 ([.size nv, Reg.put Y.enc] ++ (tabVals R ++ tabVals S))
  rw [← mapM_get_length hpv, ← hreg] at hall
  have hge : AllGe R4.size (Us.flatMap TabB.regs) := fun a ha => by
    rw [hreg] at ha; exact (List.mem_range'_1.1 ha).1
  obtain ⟨U1, U2, U3, rfl⟩ : ∃ U1 U2 U3, Us = [U1, U2, U3] := by
    have hl : Us.length = 3 := by simpa using congrArg List.length hsh
    rcases Us with _ | ⟨U1, _ | ⟨U2, _ | ⟨U3, _ | ⟨U4, Us⟩⟩⟩⟩ <;> simp at hl
    exact ⟨U1, U2, U3, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hsh
  obtain ⟨⟨s1k, s1v⟩, ⟨s2k, s2v⟩, ⟨s3k, s3v⟩⟩ := hsh
  obtain ⟨n1, k1, v1⟩ := U1
  obtain ⟨c1, rfl, hc1⟩ := Cols.shape_singleton s1k
  obtain rfl : v1 = [] := by cases v1 with | nil => rfl | cons _ _ => simp [Cols.shape] at s1v
  obtain ⟨e1, rfl⟩ : ∃ e1, c1 = .atom "" .i64 e1 := by
    cases c1 with
    | atom p1 t1 e1 => simp only [Col.shape, Col.atom.injEq, and_true] at hc1; obtain ⟨rfl, rfl⟩ := hc1; exact ⟨e1, rfl⟩
    | arr => simp [Col.shape] at hc1
    | sum => simp [Col.shape] at hc1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hall
  obtain ⟨hU1, hall⟩ := mapM_split (by simp [TabB.regs, Cols.regs, Col.regs]) hall
  obtain ⟨hU2, hU3⟩ := mapM_split (by rw [TabB.regs_length (ColsOf.shape A hRk s2k) (ColsOf.shape B hRv s2v) R]) hall
  have hU1' : [n1, e1].mapM (fun i => (R4 ++ ([.size nv, Reg.put Y.enc] ++
      (tabVals R ++ tabVals S)).toArray)[i]?) = some [.size nv, Reg.put Y.enc] := hU1
  obtain ⟨hcn', hU1''⟩ := mapM_get_cons hU1'
  refine funTab_builds (.shape hRk) (.shape hSv) (fun _ => reads_of hpv) hUs hfo
    (fun Ts => Grows.compBlocksBody Ts) ((Typed.compBlocksBody hge).mono fun _ _ => trivial) (fun kt ot h' => ?_)
    fun fg2 W ys he' hf ho s1 s2 h => hkk fg2 W (R4 ++ ys) (fun h => get_app (hE4 h)) he' hf ho s1 s2 h
  exact compBlocksBody_builds hc h63 A B C hP hRW hSW (ColsOf.shape A hRk s2k) (ColsOf.shape B hRv s2v)
    (ColsOf.shape B hSk s3k) (ColsOf.shape C hSv s3v) hU2 hU3 hcn' (mapM_get_cons hU1'').1 (by omega) hlt (hk Y hY)
    h0 hT (hU Y hY X0 h0) (fun h => he h n1 e1 _ _ s2k s2v s3k s3v) hfo
    fun fg2 W Rn ext s1 s2 h => h' fg2 W Rn ext (s1.trans s2k) (s2.trans s3v) h

/-! ### `compFromWithB` builds `Tab.compFrom` (PLAN-THM-E9c-g) -/

theorem Grows.compCutsB (bound n : Nat) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Grows I (Plan.compCutsB bound n x) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  unfold Plan.compCutsB
  dsimp only
  refine (Grows.prefixB _ _ _).bind fun q => ?_
  obtain ⟨P, _⟩ := q
  refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.posB).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
    (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.prefixB _ _ _).bind fun q => ?_
  obtain ⟨Iv, l⟩ := q
  exact (Grows.scatterB _ _ _ _ _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ => (Grows.lit _).bind fun _ =>
    (Grows.call1 _ _).bind fun _ => (Grows.gatherB _ _ _ _).bind fun _ => Grows.pure _

theorem Grows.compBlocksB (R S : TabB) (nb bid : Nat) : Grows I (Plan.compBlocksB R S nb bid) := by
  rw [compBlocksB_eq]
  exact (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.guard _ _ _).bind fun _ =>
    (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ => (Grows.clampB _ _ _).bind fun _ =>
    Grows.funT fun Us => Grows.compBlocksBody Us

theorem compFromWithB_eq (bound : Nat) (R S : TabB) (N p g f K cR cS w : Nat) :
    compFromWithB bound R S (N, p, g, f, K, cR, cS, w) = if 2 ^ 63 ≤ bound then compFromB R S (N, p, g, f, K, cR, cS, w)
      else (do
        let (_, T) ← prefixB .add K w
        iteT (← call1 (kernel% USize.decLt) #[← lit (.size bound.toUSize), T]) R.key S.val
          (compGroupsT R S (N, p, g, f, K, cR, cS, w) (compCutBlocksB bound))
          (compGroupsT R S (N, p, g, f, K, cR, cS, w) compFromB)) := rfl

theorem Grows.compCutBlocksB (bound : Nat) (R S : TabB) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Grows I (Plan.compCutBlocksB bound R S x) := by
  unfold Plan.compCutBlocksB
  exact (Grows.compCutsB _ _ _).bind fun ⟨_, _⟩ => Grows.compBlocksB _ _ _ _

theorem Typed.compCutsB {m bound n : Nat} {x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    (hx : AllGe m (reg8 x)) : Typed m (fun r => m ≤ r.1 ∧ m ≤ r.2) (Plan.compCutsB bound n x) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  simp only [reg8, AllGe, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
  obtain ⟨hN, hp, hg, -, hK, -, -, hw⟩ := hx
  unfold Plan.compCutsB
  dsimp only
  refine (Typed.prefixB hK hw).bind fun q hq => ?_
  obtain ⟨P, l⟩ := q
  refine (Typed.mapB hK hq.1 hq.1).bind fun win hwin => (Typed.mapB hK hw hw).bind fun big hbig =>
    (Typed.posB).bind fun pos hpos => (Typed.mapB hK hpos hpos).bind fun prev hprev =>
    (Typed.gatherB).bind fun pw hpw => (Typed.gatherB).bind fun pb hpb => (Typed.mapB hK hwin hpw).bind fun c1 hc1 =>
    (Typed.mapB hK hbig hpb).bind fun c2 hc2 => (Typed.mapB hK hc1 hc2).bind fun cut hcut =>
    (Typed.mapB hK hpos hpos).bind fun y hy => (Typed.mapB hK hcut hy).bind fun a ha =>
    (Typed.prefixB hK ha).bind fun q hq => ?_
  obtain ⟨Iv, last⟩ := q
  exact (Typed.scatterB).bind fun _ _ => (Typed.gatherB).bind fun _ _ => (Typed.lit _).bind fun o ho =>
    (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl; exact hq.2; exact ho)).bind fun nb hnb =>
    (Typed.gatherB).bind fun b hb => Typed.pure ⟨hnb, hb⟩

theorem Typed.compBlocksB {m nb bid : Nat} {R S : TabB} (hR : AllGe m R.regs) (hS : AllGe m S.regs) (hnb : m ≤ nb)
    (hbid : m ≤ bid) : Typed m (fun U => AllGe m U.regs) (Plan.compBlocksB R S nb bid) := by
  have hn : m ≤ R.n := hR _ (by rw [TabB.regs_eq]; simp)
  rw [compBlocksB_eq]
  refine (Typed.lit _).bind fun l hl => (Typed.call1 ?_).bind fun g hg => (Typed.guard hg ?_).bind fun _ _ =>
    (Typed.lit _).bind fun o ho => (Typed.call1 ?_).bind fun s hs => (Typed.clampB hn hbid).bind fun c hc =>
    Typed.funT ?_ fun Us hUs => Typed.compBlocksBody hUs
  · intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
  · intro a ha; simp at ha; subst ha; exact hnb
  · intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
  · intro a ha
    obtain ⟨T, hT, hTa⟩ := List.mem_flatMap.1 ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl
    · simp [TabB.regs, Cols.regs, Col.regs] at hTa; omega
    · exact hR a hTa
    · exact hS a hTa

theorem Typed.compCutBlocksB {m bound : Nat} {R S : TabB} {x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    (hR : AllGe m R.regs) (hS : AllGe m S.regs) (hx : AllGe m (reg8 x)) :
    Typed m (fun U => AllGe m U.regs) (Plan.compCutBlocksB bound R S x) := by
  unfold Plan.compCutBlocksB
  exact (Typed.compCutsB hx).bind fun ⟨_, _⟩ ⟨ha, hb⟩ => Typed.compBlocksB hR hS ha hb

/-- Every run of `b` appends at least `k` instructions to the block; at `k = 2` its body is never spliced
    (`Pushes.ns`). -/
def Pushes {α : Type} (k : Nat) (b : Bld α) : Prop :=
  ∀ is n fs gs pre x s', b.run (is, n, fs, gs, pre) = .ok (x, s') → is.size + k ≤ s'.1.size

theorem Pushes.le {α : Type} {k l : Nat} {b : Bld α} (h : Pushes k b) (hl : l ≤ k) : Pushes l b :=
  fun is n fs gs pre x s' hr => by have := h is n fs gs pre x s' hr; omega

theorem Pushes.typed {α : Type} {Q : α → Prop} {b : Bld α} (h : Typed 0 Q b) : Pushes 0 b :=
  fun is n fs gs pre x s' hr => by
    obtain ⟨js, -, e, -⟩ := h is n fs gs pre x s' (Nat.zero_le _) hr
    rw [e, Array.size_append]; omega

theorem Pushes.bind {α β : Type} {k l : Nat} {b : Bld α} {f : α → Bld β} (hb : Pushes k b)
    (hf : ∀ a, Pushes l (f a)) : Pushes (k + l) (b >>= f) := fun is n fs gs pre x s' h => by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, ⟨is1, n1, fs1, gs1, pre1⟩⟩, h₁, h₂⟩ := bind_ok h
  have e1 := hb _ _ _ _ _ _ _ h₁
  have e2 := hf a _ _ _ _ _ _ _ h₂
  simp only at e1 e2; omega

theorem Pushes.lit (v : Val) : Pushes 1 (Plan.lit v) := fun is n fs gs pre x s' h => by
  rw [← bind_pure (Plan.lit v), lit_bind_run] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  simp

theorem Pushes.throw {α : Type} {k : Nat} (e : BErr) : Pushes k (throwThe BErr e : Bld α) :=
  fun is n fs gs pre x s' h => by simp [throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h

theorem Pushes.ns {α : Type} {b : Bld α} (h : Pushes 2 b) {n : Nat} {fg : Array Fun × Array Fun} {pre : Pre} {x : α}
    {s' : Array Instr × Nat × Array Fun × Array Fun × Pre} (hr : b.run (#[], n, fg.1, fg.2, pre) = .ok (x, s')) :
    spliceable s'.1 = false := by
  have := h _ _ _ _ _ _ _ hr
  have hs : ¬ (s'.1.size ≤ 1) := by simp only [List.size_toArray, List.length_nil] at this; omega
  simp [spliceable, hs]

/-- `compBlocksB` opens with two `lit`s (its guard's bound, the `1` of `nb - 1`). -/
theorem Pushes.compBlocksB (R S : TabB) (nb bid : Nat) : Pushes 2 (Plan.compBlocksB R S nb bid) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  rw [compBlocksB_eq]
  exact ((Pushes.lit _).bind fun l => (Pushes.typed (Typed.call1 (m := 0) fun _ _ => z _)).bind fun g =>
    (Pushes.typed (Typed.guard (z g) fun _ _ => z _)).bind fun _ => (Pushes.lit _).bind fun o =>
    Pushes.typed ((Typed.call1 (m := 0) fun _ _ => z _).bind fun s _ => (Typed.clampB (z _) (z _)).bind fun c _ =>
      Typed.funT (fun _ _ => z _) fun Us hUs => Typed.compBlocksBody hUs)).le (by omega)

theorem Pushes.compCutBlocksB (bound : Nat) (R S : TabB) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Pushes 2 (Plan.compCutBlocksB bound R S x) := by
  unfold Plan.compCutBlocksB
  exact ((Pushes.typed (Typed.compCutsB (m := 0) fun _ _ => Nat.zero_le _)).bind fun ⟨_, _⟩ =>
    Pushes.compBlocksB _ _ _ _).le (by omega)

theorem Pushes.emit1 (i : Instr) : Pushes 1 (Plan.emit1 i) := fun is n fs gs pre x s' h => by
  have : (Plan.emit1 i).run (is, n, fs, gs, pre) = .ok (n, (is.push i, n + 1, fs, gs, pre)) := rfl
  rw [this] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  simp

theorem Pushes.call1 (k : Kernel) (args : Array Nat) : Pushes 1 (Plan.call1 k args) := by
  unfold Plan.call1
  dsimp only
  split
  · exact ((Pushes.typed (Typed.pure (m := 0) (Q := fun _ : PUnit => True) trivial)).bind fun _ =>
      Pushes.emit1 _).le (by omega)
  · exact ((Pushes.throw (k := 0) _).bind fun _ => Pushes.emit1 _).le (by omega)

theorem Pushes.apply (f : Nat) (args : Array Nat) (nres : Nat) : Pushes 1 (Plan.apply f args nres) :=
    fun is n fs gs pre x s' h => by
  by_cases hf : f < fs.size
  · rw [apply_run hf, emit_ok] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    simp
  · simp [Plan.apply, StateT.run_bind, StateT.run_get, hf, throwThe, MonadExceptOf.throw, MonadExcept.throw,
      err_bind_eq, Functor.map, Except.map] at h

/-- `funB` pushes an instruction when its body does: the body spliced, or one `apply`. -/
theorem Pushes.funB {α : Type} {tys : List Ty} {args : List Nat} {b : List Nat → Bld (Array Nat × List Ty × α)}
    (hb : ∀ ps, ps.length = tys.length → Pushes 1 (b ps)) : Pushes 1 (Plan.funB tys args b) := by
  intro is n fs gs pre x s' h
  by_cases hk : args.length = tys.length
  · cases hr : (b (List.range' n tys.length)).run (#[], n + tys.length, fs, gs, fun _ => Pure.pure none) with
    | error _ => simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr,
        err_bind_eq, Functor.map, Except.map] at h
    | ok p =>
      obtain ⟨⟨r, rtys, x0⟩, body, n1, fs1, gs1, pre1⟩ := p
      have hb1 := hb _ (by simp) _ _ _ _ _ _ _ hr
      simp only [List.size_toArray, List.length_nil] at hb1
      by_cases hC : spliceable body = true
      · simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
          ok_bind, Functor.map, Except.map] at h
        obtain ⟨-, rfl⟩ := h
        simp only [Array.size_append, Array.size_map]; omega
      · simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
          ok_bind, -List.filter_append] at h
        obtain ⟨ctys, hty, h⟩ := bind_ok h
        simp only [Functor.map, Except.map] at h
        split at h
        · cases h
        · rename_i v hv
          obtain ⟨r', s1⟩ := v
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          exact Pushes.apply _ _ _ _ _ _ _ _ _ _ hv
  · simp [Plan.funB, StateT.run_bind, StateT.run_get, hk, throwThe, MonadExceptOf.throw, MonadExcept.throw,
      err_bind_eq, Functor.map, Except.map] at h

theorem Pushes.tabsAt (Ts : List TabB) (rs : List Nat) : Pushes 0 (Plan.tabsAt Ts rs) := by
  unfold Plan.tabsAt
  refine Pushes.typed (Typed.foldlM (m := 0) (P := fun _ => True) Ts (fun T _ ⟨Us, rs⟩ _ => ?_) _ trivial)
  match rs with
  | n :: rs => exact (Typed.withRegs _ rs fun a _ => Nat.zero_le a).bind fun _ _ => Typed.pure trivial
  | [] => exact Typed.throw _

theorem Pushes.funT {Ts : List TabB} {b : List TabB → Bld TabB} (hb : ∀ Us, Pushes 1 (b Us)) :
    Pushes 1 (Plan.funT Ts b) := by
  obtain ⟨A, Y, h1, h2, h3, -⟩ := tabs_spec Ts
  obtain rfl : A = Ts.flatMap TabB.regs := pure_inj (h1.symm.trans (tabsRegs_eq Ts))
  unfold Plan.funT
  rw [h2, h1]
  simp only [pure_bind]
  refine (Pushes.bind (l := 0) (Pushes.funB fun ps hlen => ?_) fun x => ?_).le (by omega)
  · obtain ⟨Us, hat, -⟩ := tabsAt_regs (Ts := Ts) (ps := ps) (hlen.trans h3.symm)
    rw [hat]
    simp only [pure_bind]
    refine (Pushes.bind (l := 0) (hb Us) fun U => ?_).le (by omega)
    obtain ⟨A1, Y1, g1, g2, -⟩ := tab_spec U
    rw [g1, g2]
    simp only [pure_bind]
    exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
  · rcases x with ⟨rs, U⟩
    dsimp only
    refine (Pushes.bind (l := 0) (Pushes.tabsAt _ _) fun r => ?_).le (by omega)
    split
    · exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
    · exact Pushes.throw _

theorem Pushes.funV {n : Nat} {X : Cols} {Ts : List TabB} {b : Nat → Cols → List TabB → Bld TabB}
    (hb : ∀ n X Ts, Pushes 1 (b n X Ts)) : Pushes 1 (Plan.funV n X Ts b) := by
  unfold Plan.funV
  exact Pushes.funT fun Us => by rcases Us with _ | ⟨T, Us⟩ <;> first | exact Pushes.throw _ | exact hb _ _ _

theorem Pushes.funW {n : Nat} {ws : List Nat} {b : Nat → List Nat → Bld (Nat × List Nat)}
    (hb : ∀ n ws, Pushes 1 (b n ws)) : Pushes 1 (Plan.funW n ws b) := by
  unfold Plan.funW
  dsimp only
  refine (Pushes.bind (l := 0) (Pushes.funV fun n' X _ => ?_) fun T => ?_).le (by omega)
  · refine (Pushes.bind (k := 0) (l := 1)
      (Pushes.typed (Typed.atomWords (m := 0) (X := X) fun a _ => Nat.zero_le a)) fun es => ?_).le (by omega)
    refine (Pushes.bind (l := 0) (hb n' es) fun p => ?_).le (by omega)
    obtain ⟨k, xs⟩ := p
    exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
  · exact Pushes.typed ((Typed.atomWords (m := 0) (X := T.key) fun a _ => Nat.zero_le a).bind fun _ _ =>
      Typed.pure (Q := fun _ => True) trivial)

/-- `Typed.scanB` of one map source with the row count `n` a `D` register: its `srcB` and the `kscan` call read `n`
    without typing it. -/
theorem TypedE.scanB {m : Nat} {D : Nat → Prop} {op : Kernel.Op} {t : QAtomicType} {n P : Nat} (hn : m ≤ n ∨ D n)
    (hP : m ≤ P) : TypedE m D false (fun r => ∀ a ∈ r, m ≤ a) (Plan.scanB op t n none [P]) := by
  unfold Plan.scanB
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine (Typed.ctorB (by simp) (by simp) 0).toE.bind fun g hg => (Typed.lit _).toE.bind fun c0 h0 =>
    (Typed.lit _).toE.bind fun c1 h1 => (Typed.lit _).toE.bind fun c2 h2 => (Typed.lit _).toE.bind fun c3 h3 =>
    (TypedE.emit1 (i := .ctor 0 #[n, P] #[]) fun x hx => by
      simp [reads] at hx; rcases hx with h | h <;> subst h <;> first | exact hn | exact .inl hP).bind fun s hs =>
    (Typed.listB (rs := [s]) (by intro a ha; simp at ha; omega)).toE.bind fun l hl =>
    (Typed.listB (rs := []) nofun).toE.bind fun l1 hl1 => (Typed.listB (rs := []) nofun).toE.bind fun l2 hl2 =>
    TypedE.emitO (i := .call (kernel% Rel.Kernel.kscan).sym #[c0, c1, c2, c3, n, g, l, l1, l2]) (fun a' ha' => ?_) _
  simp [reads] at ha'
  by_cases e : a' = n
  · subst e; exact hn
  · left; omega

/-- `Typed.cellsLayB` with the count `n` and the widths `w` any `D` registers. -/
theorem TypedE.cellsLayB {m : Nat} {D : Nat → Prop} {n w P : Nat} (hn : m ≤ n ∨ D n) (hw : m ≤ w ∨ D w)
    (hP : m ≤ P) : TypedE m D false (fun r : Nat × Nat => m ≤ r.1 ∧ m ≤ r.2) (Plan.cellsLayB n w P) := by
  unfold Plan.cellsLayB
  exact (TypedE.mapB hn (.inl hP) hw).bind fun a ha => (TypedE.scanB hn hP).bind fun r hr =>
    (Typed.nth hr 0 _).toE.bind fun b hb => (Typed.pure ⟨ha, hb⟩).toE

/-- `Typed.prefixB` with `n`, `a` any registers: its `funW` is one `apply` (the body pushes the `wordsB` literals, so
    it is never spliced), which types every `D` register among them. -/
theorem TypedE.prefixB {lv : Nat} {D : Nat → Prop} {op : Kernel.Op} {n a : Nat} (hD : ∀ d, D d → d = n ∨ d = a) :
    TypedE lv D true (fun r => lv ≤ r.1 ∧ lv ≤ r.2) (Plan.prefixB op n a) := by
  unfold Plan.prefixB Plan.funW Plan.funV
  dsimp only
  refine (TypedE.bindT (R := fun r : Nat × List Nat => lv ≤ r.1 ∧ AllGe lv r.2)
    (TypedE.funTNS (fun d hd => ?_) (fun Us hUs => ?_) fun Us _ fg U s' h => Pushes.ns ?_ h) fun T hT =>
    Typed.toE ?_).bindT fun p hp => Typed.toE ?_
  · rcases hD d hd with rfl | rfl <;> simp [TabB.regs, Cols.regs, Col.regs]
  · rcases Us with _ | ⟨T, Us⟩
    · exact Typed.throw _
    have hn' : lv ≤ T.n := hUs _ (by simp [TabB.regs])
    refine (Typed.atomWords (X := T.key) fun a ha => hUs a (by simp [TabB.regs, Cols.regs_append, ha])).bind
      fun ws hws => (?_ : Typed lv (fun r : Nat × List Nat => lv ≤ r.1 ∧ AllGe lv r.2) _).bind fun p _ => ?_
    · rcases ws with _ | ⟨a', _ | ⟨_, _⟩⟩
      · exact Typed.throw _
      · exact Typed.wordsB.bind fun z hz => (Typed.scanB hn' (fun s hs => by cases hs; exact hz)
          (by intro a ha; simp at ha; have := hws a'; simp at this; omega)).bind fun r hr =>
          (Typed.nth hr 1 _).bind fun f hf => (Typed.lastB hn' hf 0).bind fun l hl =>
          (Typed.nth hr 0 _).bind fun q hq => Typed.pure ⟨hl, fun _ h => by simp at h; omega⟩
      · exact Typed.throw _
    · obtain ⟨k, xs⟩ := p
      exact Typed.pure trivial
  · rcases Us with _ | ⟨T, Us⟩
    · exact Pushes.throw _
    refine (Pushes.bind (k := 0) (l := 2)
      (Pushes.typed (Typed.atomWords (m := 0) (X := T.key) fun a _ => Nat.zero_le a)) fun ws => ?_).le (by omega)
    refine (Pushes.bind (k := 2) (l := 0) ?_ fun p => ?_).le (by omega)
    · rcases ws with _ | ⟨a', _ | ⟨_, _⟩⟩ <;> try exact Pushes.throw _
      refine ((Pushes.bind (k := 2) (l := 0) ?_ fun z => Pushes.typed ((Typed.scanB (Nat.zero_le _)
        (fun _ _ => Nat.zero_le _) (fun a _ => Nat.zero_le _)).bind fun r hr => (Typed.nth hr 1 _).bind fun f hf =>
        (Typed.lastB (Nat.zero_le _) hf 0).bind fun l hl => (Typed.nth hr 0 _).bind fun q hq =>
        Typed.pure (Q := fun _ => True) trivial))).le (by omega)
      unfold Plan.wordsB Plan.constB
      exact ((Pushes.lit _).bind fun _ => (Pushes.lit _).bind fun _ => (Pushes.lit _).bind fun _ =>
        (Pushes.lit _).bind fun _ => Pushes.call1 _ _).le (by omega)
    · obtain ⟨k, xs⟩ := p
      exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)
  · exact (Typed.atomWords (X := T.key) fun a ha => hT a (by simp [TabB.regs, Cols.regs_append, ha])).bind
      fun es hes => Typed.pure ⟨hT _ (by simp [TabB.regs]), hes⟩
  · obtain ⟨l, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ := p
    · exact Typed.throw _
    · exact Typed.pure ⟨hp.2 q (by simp), hp.1⟩
    · exact Typed.throw _

/-- `compFromB`'s `funW` body pushes its first `gatherB` after `expandB`. -/
theorem Pushes.compW (nr N p K : Nat) (ws : List Nat) : Pushes 1 (Plan.compW nr N p K ws) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  unfold Plan.compW
  split
  · refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.expandB (m := 0) (z _) (z _))) fun q => ?_).le
      (by omega)
    obtain ⟨T, G, u⟩ := q
    dsimp only
    refine (Pushes.bind (l := 0) (Pushes.call1 _ _) fun _ => Pushes.typed (Q := fun _ => True) ?_).le (by omega)
    exact Typed.gatherB.bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
      (Typed.mapB (z _) (z _) (z _)).bind fun _ _ => Typed.gatherB.bind fun _ _ => Typed.gatherB.bind fun _ _ =>
      (Typed.mapB (z _) (z _) (z _)).bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
      (Typed.mapB (z _) (z _) (z _)).bind fun _ _ => Typed.gatherB.bind fun _ _ => Typed.u64B.bind fun _ _ =>
      Typed.constB.bind fun _ _ => (Typed.mapB (z _) (z _) (z _)).bind fun _ _ =>
      Typed.pure (Q := fun _ => True) trivial
  · exact Pushes.throw _

/-- `nubB`'s body pushes its `gatherB` after `ascSeenB`. -/
theorem Pushes.nubB (n : Nat) (cs : Cols) : Pushes 1 (Plan.nubB n cs) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  unfold Plan.nubB Plan.nubFunB
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.nubBoundB (m := 0) (z _))) fun _ => ?_).le (by omega)
  refine (Pushes.bind (l := 0) (Pushes.funV fun n' X _ => ?_) fun _ =>
    Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)).le (by omega)
  refine (Pushes.bind (k := 0) (l := 1) (Pushes.typed (Typed.ascSeenB (m := 0) X (z _) fun a _ => z a))
    fun r => ?_).le (by omega)
  obtain ⟨k, g, f, p⟩ := r
  dsimp only
  exact (Pushes.bind (l := 0) (Pushes.call1 _ _) fun q => Pushes.typed
    ((Typed.gatherCols (m := 0) (ix := q) (z _) n' X (z _) fun a _ => z a).bind fun _ _ =>
      Typed.pure (Q := fun _ => True) trivial)).le (by omega)

theorem Pushes.canonT (T : TabB) : Pushes 1 (Plan.canonT T) := by
  unfold Plan.canonT
  exact (Pushes.bind (l := 0) (Pushes.nubB _ _) fun r => by
    obtain ⟨k, cs⟩ := r; exact Pushes.typed (Typed.pure (m := 0) (Q := fun _ => True) trivial)).le (by omega)

/-- `compFromB` is two plan functions (`funW`, then `canonT`'s), so it is never spliced (`Pushes.ns`). -/
theorem Pushes.compFromB (R S : TabB) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Pushes 2 (Plan.compFromB R S x) := by
  have z : ∀ a : Nat, 0 ≤ a := Nat.zero_le
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  unfold Plan.compFromB
  dsimp only
  refine (Pushes.bind (l := 1) (Pushes.funW fun n ws => Pushes.compW _ _ _ _ _) fun q => ?_).le (by omega)
  obtain ⟨T, es⟩ := q
  split
  · exact ((Pushes.typed (Typed.gatherCols (m := 0) (z _) _ _ (z _) fun a _ => z a)).bind fun _ =>
      (Pushes.typed (Typed.gatherCols (m := 0) (z _) _ _ (z _) fun a _ => z a)).bind fun _ =>
      Pushes.canonT _).le (by omega)
  · exact Pushes.throw _

/-! ### `compGroupsT`: a branch as a plan function of the sides and the groups -/

theorem Grows.compGroupsBody {b : TabB → TabB → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → Bld TabB}
    (hb : ∀ R S x, Grows I (b R S x)) (Us : List TabB) : Grows I (Plan.compGroupsBody b Us) := by
  rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨G, _ | ⟨H, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try exact Grows.throw _
  simp only [Plan.compGroupsBody]
  split
  · exact hb _ _ _
  · exact Grows.throw _

theorem Grows.compGroupsT {b : TabB → TabB → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → Bld TabB}
    (hb : ∀ R S x, Grows I (b R S x)) (R S : TabB) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Grows I (Plan.compGroupsT R S x b) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  exact Grows.funT fun Us => Grows.compGroupsBody hb Us

theorem Typed.compGroupsBody {m : Nat} {Q : TabB → Prop}
    {b : TabB → TabB → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → Bld TabB}
    (hb : ∀ R S x, AllGe m R.regs → AllGe m S.regs → AllGe m (reg8 x) → Typed m Q (b R S x)) {Us : List TabB}
    (hU : AllGe m (Us.flatMap TabB.regs)) : Typed m Q (Plan.compGroupsBody b Us) := by
  rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨G, _ | ⟨H, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try exact Typed.throw _
  have g : ∀ T ∈ [R, S, G, H], AllGe m T.regs := fun T hT a ha => hU a (List.mem_flatMap.2 ⟨T, hT, ha⟩)
  have hG := g G (by simp)
  have hH := g H (by simp)
  have hGn : m ≤ G.n := hG _ (by rw [TabB.regs_eq]; simp)
  have hHn : m ≤ H.n := hH _ (by rw [TabB.regs_eq]; simp)
  have hGk : AllGe m (Cols.regs G.key) := fun a ha => hG a (by rw [TabB.regs_eq]; simp [ha])
  have hHk : AllGe m (Cols.regs H.key) := fun a ha => hH a (by rw [TabB.regs_eq]; simp [ha])
  simp only [Plan.compGroupsBody]
  split
  · rename_i ek ev
    rw [ek] at hGk
    rw [ev] at hHk
    simp only [AllGe, Cols.regs, Col.regs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.append_nil] at hGk hHk
    refine hb _ _ _ (g R (by simp)) (g S (by simp)) ?_
    simp only [reg8, AllGe, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hGn, hGk.1, hGk.2, hHk.1, hHn, hHk.2.1, hHk.2.2.1, hHk.2.2.2⟩
  · exact Typed.throw _

theorem Typed.compGroupsT {m : Nat} {R S : TabB} {x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    {b : TabB → TabB → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → Bld TabB}
    (hR : AllGe m R.regs) (hS : AllGe m S.regs) (hx : AllGe m (reg8 x))
    (hb : ∀ R S x, AllGe m R.regs → AllGe m S.regs → AllGe m (reg8 x) → Typed m (fun U => AllGe m U.regs) (b R S x)) :
    Typed m (fun U => AllGe m U.regs) (Plan.compGroupsT R S x b) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  simp only [reg8, AllGe, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
  obtain ⟨hN, hp, hg, hf, hK, hcR, hcS, hw⟩ := hx
  refine Typed.funT ?_ fun Us hUs => Typed.compGroupsBody hb hUs
  intro a ha
  obtain ⟨T, hT, hTa⟩ := List.mem_flatMap.1 ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact hR a hTa
  · exact hS a hTa
  · simp [TabB.regs, Cols.regs, Col.regs] at hTa; omega
  · simp [TabB.regs, Cols.regs, Col.regs] at hTa; omega

/-- **`compGroupsBody b` is never spliced** where `b` is not (`Typed.funTNS`' `hns`). -/
theorem compGroupsBody_ns {b : TabB → TabB → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → Bld TabB}
    (hb : ∀ R S x n (fg : Array Fun × Array Fun) U s',
      (b R S x).run (#[], n, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, s') →
      spliceable s'.1 = false) (Us : List TabB)
    (n : Nat) (fg : Array Fun × Array Fun) (U : TabB) (s' : Array Instr × Nat × Array Fun × Array Fun × Pre)
    (h : (compGroupsBody b Us).run (#[], n, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, s')) :
    spliceable s'.1 = false := by
  rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨G, _ | ⟨H, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try exact Pushes.ns (Pushes.throw _) h
  simp only [Plan.compGroupsBody] at h
  split at h
  · exact hb _ _ _ _ _ _ _ h
  · exact Pushes.ns (Pushes.throw _) h

/-- **`compGroupsT` builds what `b` builds**: `R'`, `S'` hold `R`, `S` in `rs` and the registers `x1 … x8` the values
    `v1 … v8`; `hB` builds `b` on any parameter tables of the shapes of `R'`, `S'` and parameter registers holding the
    same, and `kk` continues on a table of `R'`'s key and `S'`'s value shape holding `Y`. -/
theorem compGroupsT_builds {A B C : Obj} {R : Tab A B} {S : Tab B C} {Y : Tab A C} {R' S' : TabB}
    {x1 x2 x3 x4 x5 x6 x7 x8 : Nat} {v1 v2 v3 v4 v5 v6 v7 v8 : Val}
    {b : TabB → TabB → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → Bld TabB}
    {fg : Array Fun × Array Fun} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hSk : ColsOf B S'.key) (hSv : ColsOf C S'.val)
    (hR : TabHolds R' R rs) (hS : TabHolds S' S rs)
    (hx : [x1, x2, x3, x4, x5, x6, x7, x8].mapM (fun i => rs[i]?) = some [v1, v2, v3, v4, v5, v6, v7, v8])
    (hfo : Ordered fg.1) (hb : ∀ R S x, Grows I (b R S x))
    (hT : ∀ m R S x, AllGe m R.regs → AllGe m S.regs → AllGe m (reg8 x) → Typed m (fun _ => True) (b R S x))
    (hB : ∀ (R1 S1 : TabB) (y1 y2 y3 y4 y5 y6 y7 y8 : Nat) (Rn : Array Val), Extends rs Rn →
      Cols.shape R1.key = Cols.shape R'.key → Cols.shape R1.val = Cols.shape R'.val →
      Cols.shape S1.key = Cols.shape S'.key → Cols.shape S1.val = Cols.shape S'.val →
      TabHolds R1 R Rn → TabHolds S1 S Rn →
      [y1, y2, y3, y4, y5, y6, y7, y8].mapM (fun i => Rn[i]?) = some [v1, v2, v3, v4, v5, v6, v7, v8] →
      ∀ (kt : TabB → Bld (Array Nat)) (ot : Array Val), (∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn' : Array Val),
        Extends Rn Rn' → Cols.shape W.key = Cols.shape R'.key → Cols.shape W.val = Cols.shape S'.val →
        TabHolds W Y Rn' → Builds abiOf I fg2 fg2 (kt W) Rn' ot) →
      ∃ fg', Builds abiOf I fg fg' (b R1 S1 (y1, y2, y3, y4, y5, y6, y7, y8) >>= kt) Rn ot)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → Cols.shape W.key = Cols.shape R'.key → Cols.shape W.val = Cols.shape S'.val →
      TabHolds W Y (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (compGroupsT R' S' (x1, x2, x3, x4, x5, x6, x7, x8) b >>= kk) rs out := by
  obtain ⟨h1, hx'⟩ := mapM_get_cons hx
  obtain ⟨h2, hx'⟩ := mapM_get_cons hx'
  obtain ⟨h3, hx'⟩ := mapM_get_cons hx'
  obtain ⟨h4, hx'⟩ := mapM_get_cons hx'
  obtain ⟨h5, hx'⟩ := mapM_get_cons hx'
  obtain ⟨h6, hx'⟩ := mapM_get_cons hx'
  obtain ⟨h7, hx'⟩ := mapM_get_cons hx'
  obtain ⟨h8, -⟩ := mapM_get_cons hx'
  let G : TabB := ⟨x1, [.atom "" .i64 x2, .atom "" .i64 x3], []⟩
  let H : TabB := ⟨x5, [.atom "" .i64 x4, .atom "" .i64 x6, .atom "" .i64 x7, .atom "" .i64 x8], []⟩
  show ∃ fg', Builds abiOf I fg fg' (funT [R', S', G, H] (compGroupsBody b) >>= kk) rs out
  have hpv : ([R', S', G, H].flatMap TabB.regs).mapM (fun i => rs[i]?) =
      some (tabVals R ++ (tabVals S ++ ([v1, v2, v3] ++ [v5, v4, v6, v7, v8]))) := by
    unfold TabHolds at hR hS
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mapM_append, List.mapM_append, List.mapM_append, hR, hS]
    simp [G, H, TabB.regs, Cols.regs, Col.regs, h1, h2, h3, h4, h5, h6, h7, h8]
  obtain ⟨Us, hUs, hsh, hreg⟩ := tabsAt_range [R', S', G, H] rs.size []
  rw [List.append_nil] at hUs
  have hall := mapM_range_append rs (tabVals R ++ (tabVals S ++ ([v1, v2, v3] ++ [v5, v4, v6, v7, v8])))
  rw [← mapM_get_length hpv, ← hreg] at hall
  have hge : AllGe rs.size (Us.flatMap TabB.regs) := fun a ha => by
    rw [hreg] at ha; exact (List.mem_range'_1.1 ha).1
  obtain ⟨U1, U2, U3, U4, rfl⟩ : ∃ U1 U2 U3 U4, Us = [U1, U2, U3, U4] := by
    have hl : Us.length = 4 := by simpa using congrArg List.length hsh
    rcases Us with _ | ⟨U1, _ | ⟨U2, _ | ⟨U3, _ | ⟨U4, _ | ⟨U5, Us⟩⟩⟩⟩⟩ <;> simp at hl
    exact ⟨U1, U2, U3, U4, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hsh
  obtain ⟨⟨s1k, s1v⟩, ⟨s2k, s2v⟩, ⟨s3k, s3v⟩, ⟨s4k, s4v⟩⟩ := hsh
  obtain ⟨n3, k3, w3⟩ := U3
  obtain ⟨n4, k4, w4⟩ := U4
  obtain rfl : w3 = [] := by cases w3 with | nil => rfl | cons _ _ => simp [G, Cols.shape] at s3v
  obtain rfl : w4 = [] := by cases w4 with | nil => rfl | cons _ _ => simp [H, Cols.shape] at s4v
  obtain ⟨e3, rfl, l3⟩ := Cols.shape_atoms (es := [x2, x3]) s3k
  obtain ⟨e4, rfl, l4⟩ := Cols.shape_atoms (es := [x4, x6, x7, x8]) s4k
  obtain ⟨a3, b3, rfl⟩ : ∃ a b, e3 = [a, b] := by
    rcases e3 with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at l3
    exact ⟨a, b, rfl⟩
  obtain ⟨f4, c4, d4, w4', rfl⟩ : ∃ a b c d, e4 = [a, b, c, d] := by
    rcases e4 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at l4
    exact ⟨a, b, c, d, rfl⟩
  have hU1k := ColsOf.shape A hRk s1k
  have hU1v := ColsOf.shape B hRv s1v
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hall
  obtain ⟨hU1, hall⟩ := mapM_split (by rw [TabB.regs_length hU1k hU1v R]) hall
  obtain ⟨hU2, hall⟩ := mapM_split (by rw [TabB.regs_length (ColsOf.shape B hSk s2k) (ColsOf.shape C hSv s2v) S]) hall
  obtain ⟨hU3, hU4⟩ := mapM_split (by simp [TabB.regs, Cols.regs, Col.regs]) hall
  simp only [TabB.regs, List.map_cons, List.map_nil, List.append_nil, Cols.regs, Col.regs, List.cons_append,
    List.nil_append] at hU3 hU4
  obtain ⟨g1, hU3⟩ := mapM_get_cons hU3
  obtain ⟨g2, hU3⟩ := mapM_get_cons hU3
  obtain ⟨g3, -⟩ := mapM_get_cons hU3
  obtain ⟨g5, hU4⟩ := mapM_get_cons hU4
  obtain ⟨g4, hU4⟩ := mapM_get_cons hU4
  obtain ⟨g6, hU4⟩ := mapM_get_cons hU4
  obtain ⟨g7, hU4⟩ := mapM_get_cons hU4
  obtain ⟨g8, -⟩ := mapM_get_cons hU4
  refine funTab_builds (.shape hRk) (.shape hSv) (fun _ => reads_of hpv) hUs hfo
    (fun Ts => Grows.compGroupsBody hb Ts) (Typed.compGroupsBody (hT _) hge) (fun kt ot h' => ?_) hkk
  simp only [compGroupsBody, List.map_cons, List.map_nil]
  exact hB U1 U2 n3 a3 b3 f4 n4 c4 d4 w4' _ (fun h => get_app h) s1k s1v s2k s2v hU1 hU2
    (by simp [g1, g2, g3, g4, g5, g6, g7, g8]) kt ot h'

/-- `compCuts`' answer: `none` exactly where the last word of the prefix sum of `w` is within `bound`; a block count is
    the cuts' last prefix word plus one, so at least one. -/
theorem compCuts_ok {bound : Nat} {n N K : USize} {p g f cR cS w P : Enc} {o : Option (Nat × Arr .i64 n)}
    (hP : colPrefix .add K w = .ok P) (h : Tab.compCuts bound n (N, p, g, f, K, cR, cS, w) = .ok o) :
    (o = none ↔ lastCount K P (colPrefix_closed hP).2.1 (colPrefix_closed hP).2.2 ≤ bound) ∧
      ∀ nb X, o = some (nb, X) → 0 < nb := by
  unfold Tab.compCuts at h
  dsimp only at h
  split at h
  · cases h
  rename_i P' hP'
  obtain rfl : P' = P := by rw [hP] at hP'; exact (Except.ok.inj hP').symm
  split at h
  · rename_i hle
    cases h
    exact ⟨iff_of_true rfl hle, fun _ _ h => by cases h⟩
  · rename_i hgt
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨iff_of_false (by simp) hgt, fun nb X h => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    omega

open Rel.Verify in
/-- **`compGroups`' expansion is at most `n · m` rows**: the prefix sum of `w` answers, and its last word is
    `Σ cR[G] · cS[G]`, where the groups are disjoint (`Σ cR = n`) and each `cS[G] ≤ m` (as in `Tab.compOne_canon`). -/
theorem compGroups_rows {A B C : Obj} {L : Tab A B} {S : Tab B C} {N K : USize} {p g f cR cS w : Enc}
    (h : L.compGroups S = .ok (N, p, g, f, K, cR, cS, w)) :
    (∃ P, colPrefix .add K w = .ok P) ∧ ∀ P (hP : colPrefix .add K w = .ok P),
      lastCount K P (colPrefix_closed hP).2.1 (colPrefix_closed hP).2.2 ≤ L.n.toNat * S.n.toNat ∧
      (0 < K.toNat → ((Enc.raw .i64 K P)[K.toNat - 1]?.getD 0).toNat < 2 ^ 63) := by
  dsimp only [Tab.compGroups] at h
  split at h; · cases h
  rename_i hnm
  rw [pure_bind] at h
  obtain ⟨N0, hcat, h⟩ := except_bind_ok h; try dsimp only at h
  obtain ⟨z, hz, h⟩ := except_bind_ok h
  obtain ⟨es, hes, h⟩ := except_bind_ok h
  obtain ⟨⟨vs, p0⟩, hasc, h⟩ := except_bind_ok h; try dsimp only at h
  obtain ⟨⟨k, g0, f0⟩, hseen, h⟩ := except_bind_ok h; try dsimp only at h
  obtain ⟨lt, hlt, h⟩ := except_bind_ok h
  obtain ⟨cR0, hcR, h⟩ := except_bind_ok h
  obtain ⟨c1, hc1, h⟩ := except_bind_ok h
  obtain ⟨cnt, hcnt, h⟩ := except_bind_ok h
  obtain ⟨cS0, hcS, h⟩ := except_bind_ok h
  obtain ⟨w0, hw, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, hK0, -, -, hw0⟩ := h
  subst hK0 hw0
  have hNn := catRows_ok hcat
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hNU := N0.toNat_lt_size
  obtain ⟨cs, hcs, hp, hkq⟩ := kasc_grade hasc (ValsB.cols_wf _ hes)
  obtain ⟨hperm, hsort⟩ := ascGrade_spec N0.toNat (ascKeys N0 es)
  obtain ⟨hk, hg, hf⟩ := kseen_ok hseen
  generalize ascGrade N0.toNat (ascKeys N0 es) = ps at hp hkq hperm hsort
  generalize seenKey N0 ((es.map (·.1)).zip vs) = Kk at hk hg hf hkq
  have hlen : ps.length = N0.toNat := by simpa using hperm.length_eq
  have hpsN : ∀ q < N0.toNat, ps[q]?.getD 0 < N0.toNat := fun q hq => by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem _))
  have hkN : k ≤ N0.toNat := by rw [hk]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hK : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
  have hpw : ∀ q < N0.toNat, (Enc.raw .i64 N0 p0)[q]?.getD 0 = (ps[q]?.getD 0).toUInt64 := fun q hq => by
    rw [hp]; simp [List.getElem?_eq_getElem (show q < ps.length by omega)]
  have hgw : ∀ q < N0.toNat, (Enc.raw .i64 N0 g0)[q]?.getD 0 = (Verify.groupOf Kk N0.toNat q).toUInt64 := fun q hq => by
    rw [hg, (wordsFoR_closed _ (by simp)).2.1]; simp [hq]
  have hgr : ∀ q < N0.toNat, Verify.groupOf Kk N0.toNat q < k := fun q hq => by
    have := groupOf_lt (g := Kk) (m := N0.toNat) hq; omega
  have hnU : L.n.toUInt64 = L.n.toNat.toUInt64 := UInt64.toNat_inj.mp (by simp <;> omega)
  have hltw : ∀ q < N0.toNat, (Enc.raw .i64 N0 lt)[q]?.getD 0 =
      if decide (ps[q]?.getD 0 < L.n.toNat) then 1 else 0 := fun q hq => by
    have e := (colMap_post hlt).2 q hq
    -- `gt` with the constant on its left is `lt` with it on its right, by `Op.eval`
    change Kernel.Op.lt.eval ((Enc.raw .i64 N0 p0)[q]?.getD 0) L.n.toUInt64 = _ at e
    rw [hpw q hq, hnU,
      eval_lt_nat (by have := hpsN q hq; omega) (by omega), Except.ok.injEq] at e
    rw [← e]; simp
  obtain ⟨cRN, hcRN⟩ : ∃ F : Nat → Nat, F = fun G => (List.range N0.toNat).countP
      fun q => Verify.groupOf Kk N0.toNat q == G && decide (ps[q]?.getD 0 < L.n.toNat) := ⟨_, rfl⟩
  obtain ⟨cntN, hcntN⟩ : ∃ F : Nat → Nat, F = fun G => (List.range N0.toNat).countP
      fun q => Verify.groupOf Kk N0.toNat q == G && true := ⟨_, rfl⟩
  have hcRw : ∀ G < k, (Enc.raw .i64 k.toUSize cR0)[G]?.getD 0 = (cRN G).toUInt64 := fun G hG => by
    rw [scatter_add_count hcR ((colMap_closed (by lockstep) hlt).2.2) (Verify.groupOf Kk N0.toNat)
      (fun q => decide (ps[q]?.getD 0 < L.n.toNat)) hgw (fun q hq => by have := hgr q hq; omega) hltw G (by omega), hcRN]
  have hcntw : ∀ G < k, (Enc.raw .i64 k.toUSize cnt)[G]?.getD 0 = (cntN G).toUInt64 := fun G hG => by
    rw [scatter_add_count hcnt (kscatter_plain hc1 rfl) (Verify.groupOf Kk N0.toNat) (fun _ => true) hgw
      (fun q hq => by have := hgr q hq; omega) (fun q hq => by rw [colConst_raw hc1]; simp [hq]) G (by omega), hcntN]
  have hle : ∀ G, cRN G ≤ cntN G := fun G => by
    rw [hcRN, hcntN]; exact List.countP_mono_left fun x _ hx => by simp at hx ⊢; exact hx.1
  have hmap : (List.range N0.toNat).map (fun q => ps[q]?.getD 0) = ps :=
    List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp [List.getElem?_eq_getElem h2]
  have hcntR : (List.range N0.toNat).countP (fun q => decide (ps[q]?.getD 0 < L.n.toNat)) = L.n.toNat := by
    have := List.countP_map (p := fun x => decide (x < L.n.toNat)) (f := fun q => ps[q]?.getD 0)
      (l := List.range N0.toNat)
    rw [hmap, hperm.countP_eq, countP_range_lt] at this
    rw [show (fun q => decide (ps[q]?.getD 0 < L.n.toNat)) =
      (fun x => decide (x < L.n.toNat)) ∘ (fun q => ps[q]?.getD 0) from rfl, ← this]; omega
  have hsumR : ((List.range k).map cRN).sum = L.n.toNat := by
    have := sum_countP_groups (Verify.groupOf Kk N0.toNat) (fun q => decide (ps[q]?.getD 0 < L.n.toNat))
      (List.range N0.toNat) k
    simp only at this
    rw [hcRN, this]
    exact (List.countP_congr fun q hq => by simp [hgr q (List.mem_range.1 hq)]).trans hcntR
  have hbm : ∀ G, cntN G - cRN G ≤ S.n.toNat := fun G => by
    have h1 := countP_split (fun q => Verify.groupOf Kk N0.toNat q == G && true)
      (fun q => decide (ps[q]?.getD 0 < L.n.toNat)) (List.range N0.toNat)
    have h2 := countP_split (fun _ => true) (fun q => decide (ps[q]?.getD 0 < L.n.toNat)) (List.range N0.toNat)
    have h3 : (List.range N0.toNat).countP (fun q => (Verify.groupOf Kk N0.toNat q == G && true) &&
        !decide (ps[q]?.getD 0 < L.n.toNat)) ≤
        (List.range N0.toNat).countP (fun q => true && !decide (ps[q]?.getD 0 < L.n.toNat)) :=
      List.countP_mono_left fun x _ hx => by simp at hx ⊢; exact hx.2
    have h4 : (List.range N0.toNat).countP (fun q => (Verify.groupOf Kk N0.toNat q == G && true) &&
        decide (ps[q]?.getD 0 < L.n.toNat)) = cRN G := by
      rw [hcRN]; exact List.countP_congr fun x _ => by simp
    have h5 : (List.range N0.toNat).countP (fun q => true && decide (ps[q]?.getD 0 < L.n.toNat)) = L.n.toNat := by
      exact (List.countP_congr fun x _ => by simp).trans hcntR
    have h6 : (List.range N0.toNat).countP (fun _ => true) = N0.toNat := by simp
    have h7 : cntN G = (List.range N0.toNat).countP (fun q => Verify.groupOf Kk N0.toNat q == G && true) := by
      rw [hcntN]
    omega
  obtain ⟨wN, hwN⟩ : ∃ F : Nat → Nat, F = fun G => cRN G * (cntN G - cRN G) := ⟨_, rfl⟩
  have hSk : ((List.range k).map wN).sum ≤ L.n.toNat * S.n.toNat := by
    have := sum_mul_le cRN (fun G => cntN G - cRN G) S.n.toNat hbm k
    rw [hsumR, Nat.mul_comm S.n.toNat] at this; rw [hwN]; exact this
  have hcSw : ∀ G < k, (Enc.raw .i64 k.toUSize cS0)[G]?.getD 0 = (cntN G - cRN G).toUInt64 := fun G hG => by
    have e := (colMap_raw hcS).2.2.2 G (by omega)
    rw [hcntw G hG, hcRw G hG] at e; simp only [Kernel.Op.eval, Except.ok.injEq] at e
    rw [← e, toUInt64_sub (hle G)]
  have hww : ∀ G < k.toUSize.toNat, (Enc.raw .i64 k.toUSize w0)[G]?.getD 0 = (wN G).toUInt64 := fun G hG => by
    have e := (colMap_raw hw).2.2.2 G hG
    rw [hcRw G (by omega), hcSw G (by omega)] at e; simp only [Kernel.Op.eval, Except.ok.injEq] at e
    rw [← e, hwN]; exact (UInt64.ofNat_mul _ _).symm
  refine ⟨?_, fun P hP => ?_⟩
  · -- the prefix sum answers: one `kscan .add` from a `colConst` seed (as `whereCol_ok`)
    obtain ⟨md, pk, hz'⟩ := colConst_ok k.toUSize 0
    have zv : Enc.Valid k.toUSize (.foR md pk) := (kscatter_closed hz').1
    have sz := (foRWords_raw _ _ _ _ ((foRWords_valid "" k.toUSize _).1 zv)).2
    obtain ⟨sk, hsk⟩ := kscan_ok (op := .add) (rev := false) (s := .i64) (t := .i64) (n := k.toUSize)
      (seg := some (.foR md pk)) (c := .foR md pk) (cs := [w0]) (fun _ h => by cases h; simp [Enc.raw])
      (by simp [sz, (colMap_raw hw).2.2.1])
      (by simp [(colMap_closed (by lockstep) hw).2.2]; exact kscatter_plain hz' rfl)
      (kscanStream_ne (by decide) _ _ _) rfl (by simp [Kernel.Op.eval])
    have hsk' : kscan .add false .i64 .i64 k.toUSize (some (.foR md pk))
        [(k.toUSize, .foR md pk), (k.toUSize, w0)] = .ok sk := hsk
    exact ⟨sk.1, by unfold colPrefix; simp only [hz', hsk', Bind.bind, Except.bind, Pure.pure, Except.pure]⟩
  · obtain ⟨_, _, -, hk0, hr0e⟩ := colPrefix_kscan hP
    have hl := colPrefix_add_sum hP wN hww
    have hlw : 0 < k.toUSize.toNat → (Enc.raw .i64 k.toUSize P)[k.toUSize.toNat - 1]?.getD 0 =
        (((List.range k).map wN).sum).toUInt64 :=
      fun h0 => by rw [hl _ (by omega), hK, Nat.sub_add_cancel (by omega)]
    refine ⟨?_, fun h0 => ?_⟩
    · rw [lastCount_eq (colPrefix_closed hP).2.1 (colPrefix_closed hP).2.2 (hr0e ▸ kscan_foR hk0)
        (x := ((List.range k).map wN).sum) (by omega) hlw
        (fun h0 => by rw [hK] at h0; subst h0; rfl)]
      exact hSk
    · rw [hlw h0, toNat_toUInt64 (by omega)]; omega

/-- **Within `bound ≥ n · m` the cuts are one block**: `compCuts` answers `none` (`compGroups_rows`). -/
theorem compCuts_none {A B C : Obj} {L : Tab A B} {S : Tab B C} {bound : Nat} (hb : L.n.toNat * S.n.toNat ≤ bound)
    {x : USize × Enc × Enc × Enc × USize × Enc × Enc × Enc} (hx : L.compGroups S = .ok x) :
    Tab.compCuts bound L.n x = .ok none := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  obtain ⟨⟨P, hP⟩, hle⟩ := compGroups_rows hx
  unfold Tab.compCuts
  dsimp only
  split
  · rename_i hP'; rw [hP] at hP'; cases hP'
  · rename_i P' hP'
    rw [if_pos (Nat.le_trans (hle P' hP').1 hb)]; rfl

/-- A branch `b` of an `iteT` on sides of the shapes `ks`, `vs` runs from any register count and functions: what
    `iteT_true_builds` / `iteT_false_builds` ask of the branch not taken, which no lemma proves (as G2, E12). -/
def BranchRuns (I : Array Fun × Array Fun → Prop) (ks vs : Cols) (b : Bld TabB) : Prop :=
  ∀ (c n : Nat) (fg1 : Array Fun × Array Fun) (pre : Pre), ∃ re je n' fg2,
    (iteFlat c ks vs (Cols.regs (ks ++ vs)).length (funT [] fun _ => b)).run
      (#[], n, fg1.1, fg1.2, pre) = .ok (re, je, n', fg2.1, fg2.2, pre) ∧
      (∃ a, fg2.1 = fg1.1 ++ a) ∧ GExt I fg1 fg2

/-! ### `Runs`: a builder's run succeeds (run totality: `BranchRuns`, G2, E12) -/

/-- Every run of `b` succeeds, answering `x` with `Q x`, and only extends the globals. The block, the registers and the
    functions of that run are `Typed`'s (applied to the run this gives), so `Q` holds only shape facts. -/
def Runs (I : Array Fun × Array Fun → Prop) {α : Type} (Q : α → Prop) (b : Bld α) : Prop :=
  ∀ s, ∃ x s', b.run s = .ok (x, s') ∧ GExt I (s.2.2.1, s.2.2.2.1) (s'.2.2.1, s'.2.2.2.1) ∧ s'.2.2.2.2 = s.2.2.2.2 ∧ Q x

theorem Runs.mono {α : Type} {Q Q' : α → Prop} {b : Bld α} (h : Runs I Q b) (hq : ∀ x, Q x → Q' x) : Runs I Q' b :=
  fun s => let ⟨x, s', e, g, hp, q⟩ := h s; ⟨x, s', e, g, hp, hq x q⟩

theorem Runs.pure {α : Type} {Q : α → Prop} {x : α} (hx : Q x) : Runs I Q (Pure.pure x : Bld α) :=
  fun s => ⟨x, s, rfl, GExt.refl _, rfl, hx⟩

theorem Runs.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {b : Bld α} {f : α → Bld β} (hb : Runs I Q b)
    (hf : ∀ a, Q a → Runs I R (f a)) : Runs I R (b >>= f) := fun s => by
  obtain ⟨a, s1, e1, g1, hp1, q1⟩ := hb s
  obtain ⟨x, s2, e2, g2, hp2, q2⟩ := hf a q1 s1
  exact ⟨x, s2, by rw [StateT.run_bind, e1, ok_bind]; exact e2, g1.trans g2, hp2.trans hp1, q2⟩

theorem Runs.emit (i : Instr) (nres : Nat) : Runs I (fun r : Array Nat => r.size = nres) (Plan.emit i nres) :=
  fun ⟨is, n, fs, gs, pre⟩ => ⟨_, _, emit_ok i nres is n fs gs pre, GExt.refl _, rfl, by simp⟩

theorem Runs.emit1 (i : Instr) : Runs I (fun _ => True) (Plan.emit1 i) :=
  fun ⟨is, n, fs, gs, pre⟩ => ⟨n, (is.push i, n + 1, fs, gs, pre), rfl, GExt.refl _, rfl, trivial⟩

theorem Runs.lit (v : Val) : Runs I (fun _ => True) (Plan.lit v) := Runs.emit1 _

/-- `call1` of a kernel declared with one result (`k.res.size = 1`, by `rfl` at a named kernel). -/
theorem Runs.call1 {k : Kernel} (args : Array Nat) (hk : k.res.size = 1) : Runs I (fun _ => True) (Plan.call1 k args) := by
  unfold Plan.call1
  dsimp only
  split
  · exact (Runs.pure (Q := fun _ : PUnit => True) trivial).bind fun _ _ => Runs.emit1 _
  · rename_i h; simp [hk] at h

theorem Runs.callK (k : Kernel) (args : Array Nat) : Runs I (fun r => r.size = k.res.size) (Plan.callK k args) :=
  Runs.emit _ _

theorem Runs.nth {rs : Array Nat} {i : Nat} (who : String) (hi : i < rs.size) :
    Runs I (fun r => rs[i]? = some r) (Plan.nth rs i who) := by
  unfold Plan.nth
  simp only [Array.getElem?_eq_getElem hi]
  exact Runs.pure rfl

/-- `funB` runs when its body runs at every register count, answering no more result registers than types, and is
    `Typed` there: `cloTys` then types every register below the call that the body reads (`Typed`) or answers (`rtys`),
    and `addFun`'s function is earlier than the `apply`. -/
theorem Runs.funB {α : Type} {Q : Array Nat × List Ty × α → Prop} {tys : List Ty} {args : List Nat}
    {b : List Nat → Bld (Array Nat × List Ty × α)} (hk : args.length = tys.length)
    (hb : ∀ n, Runs I (fun x => x.1.size ≤ x.2.1.length ∧ Q x) (b (List.range' n tys.length)))
    (ht : ∀ n, Typed n (fun _ => True) (b (List.range' n tys.length))) :
    Runs I (fun x : Array Nat × α => ∃ r rtys, Q (r, rtys, x.2) ∧ r.size = x.1.size) (Plan.funB tys args b) := by
  have hm : ∀ {β : Type} (f : PUnit → β) (s st : Array Instr × Nat × Array Fun × Array Fun × Pre),
      (StateT.map f (set s : Bld PUnit)).run st = .ok (f ⟨⟩, s) := fun _ _ _ => rfl
  rintro ⟨is, n, fs, gs, pre⟩
  obtain ⟨⟨r, rtys, x0⟩, ⟨body, n1, fs1, gs1, pre1⟩, hr, hg1, -, hsz, hq⟩ :=
    hb n (#[], n + tys.length, fs, gs, fun _ => Pure.pure none)
  obtain ⟨js, fa, e1, f1, -, -, t1⟩ := ht n _ _ _ _ _ _ _ (by omega) hr
  simp only [Array.empty_append] at e1 f1 hsz
  subst e1 f1
  obtain ⟨ts, hts⟩ : ∃ ts, Plan.cloTys (fs ++ fa) gs1 is body n r rtys
      ((readsB n body.toList ++ r.toList).filter (· < n)).eraseDups = .ok ts := by
    unfold Plan.cloTys
    refine Rel.mapM_ok_of fun a ha => ?_
    simp only [mem_eraseDups, List.mem_filter, List.mem_append, decide_eq_true_eq] at ha
    obtain ⟨ha | ha, hlt⟩ := ha
    · obtain ⟨t, ht'⟩ := t1 #[] a ha hlt
      rw [Array.append_empty] at ht'
      exact ⟨t, by simp [ht'] <;> rfl⟩
    · obtain ⟨j, hj, hjl⟩ := idxOf?_of_mem ha
      have hjt : j < rtys.length := by simp only [Array.length_toList] at hjl; omega
      cases hu : useTyB (fs ++ fa) a body.toList with
      | some t => exact ⟨t, by simp <;> rfl⟩
      | none => exact ⟨rtys[j], by simp [hj, List.getElem?_eq_getElem hjt] <;> rfl⟩
  cases hrun : (Plan.funB tys args b).run (is, n, fs, gs, pre) with
  | error e =>
    exfalso
    by_cases hC : spliceable body = true
    · simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
        ok_bind, Functor.map, Except.map] at hrun
      rw [hm] at hrun; cases hrun
    · simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
        ok_bind, -List.filter_append] at hrun
      rw [hts] at hrun; simp only [monadLift, MonadLift.monadLift, Except.mapError, ok_bind] at hrun
      simp only [Functor.map, Except.map] at hrun
      split at hrun
      · rename_i e' hv
        rcases addFun_spec (fs ++ fa) _ with ⟨e2, hlt, -⟩ | ⟨e2, e3⟩
        · rw [e2] at hv; rw [apply_run hlt, emit_ok] at hv; cases hv
        · rw [e2] at hv; rw [apply_run (by rw [e3]; simp), emit_ok] at hv; cases hv
      · cases hrun
  | ok v =>
    obtain ⟨x, s'⟩ := v
    refine ⟨x, s', rfl, ?_⟩
    by_cases hC : spliceable body = true
    · simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
        ok_bind, Functor.map, Except.map] at hrun
      rw [hm] at hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
      exact ⟨hg1, rfl, r, rtys, hq, by simp⟩
    · simp [Plan.funB, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self, hk, hr, hC,
        ok_bind, -List.filter_append] at hrun
      rw [hts] at hrun; simp only [monadLift, MonadLift.monadLift, Except.mapError, ok_bind] at hrun
      simp only [Functor.map, Except.map] at hrun
      split at hrun
      · cases hrun
      · rename_i v hv
        obtain ⟨r', s1⟩ := v
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun)
        rcases addFun_spec (fs ++ fa) _ with ⟨e2, hlt, -⟩ | ⟨e2, e3⟩
        · rw [e2] at hv; rw [apply_run hlt, emit_ok] at hv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hv)
          exact ⟨hg1, rfl, r, rtys, hq, by simp⟩
        · rw [e2] at hv; rw [apply_run (by rw [e3]; simp), emit_ok] at hv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hv)
          exact ⟨hg1.trans (GExt.funs ⟨_, Array.push_eq_append⟩ rfl), rfl, r, rtys, hq, by simp⟩

/-- `funT` runs when its body runs on every tables of the shapes of `Ts` and is `Typed` on tables above any `m`; its
    answer has the shapes of the body's. -/
theorem Runs.funT {Ts : List TabB} {Q : TabB → Prop} {b : List TabB → Bld TabB}
    (hb : ∀ Us, Us.map (fun U => (Cols.shape U.key, Cols.shape U.val)) =
      Ts.map (fun T => (Cols.shape T.key, Cols.shape T.val)) → Runs I Q (b Us))
    (ht : ∀ m Us, AllGe m (Us.flatMap TabB.regs) → Typed m (fun _ => True) (b Us)) :
    Runs I (fun V => ∃ U, Q U ∧ Cols.shape V.key = Cols.shape U.key ∧ Cols.shape V.val = Cols.shape U.val)
      (Plan.funT Ts b) := by
  obtain ⟨A, Y, h1, h2, h3, -⟩ := tabs_spec Ts
  obtain rfl : A = Ts.flatMap TabB.regs := pure_inj (h1.symm.trans (tabsRegs_eq Ts))
  unfold Plan.funT
  rw [h2, h1]
  simp only [pure_bind]
  refine (Runs.funB (Q := fun x => x.2.2.regs = x.1.toList ∧ Q x.2.2) h3 (fun n => ?_) (fun n => ?_)).bind
    fun x hx => ?_
  · obtain ⟨Us, hat, hsh, -⟩ := tabsAt_range Ts n []
    rw [List.append_nil, h3] at hat
    rw [hat]
    simp only [pure_bind]
    refine (hb Us hsh).bind fun U hU => ?_
    obtain ⟨A1, Y1, g1, g2, g3, -⟩ := tab_spec U
    obtain rfl : A1 = U.regs := by simpa using pure_inj (g1.symm.trans (tabsRegs_eq [U]))
    rw [g1, g2]
    simp only [pure_bind]
    exact Runs.pure ⟨by simp [g3], by simp, hU⟩
  · obtain ⟨Us, hat, hUs⟩ := tabsAt_regs (Ts := Ts) (ps := List.range' n Y.flatten.length) (by simp [h3])
    rw [hat]
    simp only [pure_bind]
    refine (ht n Us (by rw [hUs]; intro a ha; simp [List.mem_range'] at ha; omega)).bind fun U _ => ?_
    obtain ⟨A1, Y1, g1, g2, -⟩ := tab_spec U
    rw [g1, g2]
    simp only [pure_bind]
    exact Typed.pure trivial
  · rcases x with ⟨rs, U⟩
    obtain ⟨r, rtys, ⟨hr, hQ⟩, hsz⟩ := hx
    simp only at hr hQ hsz
    obtain ⟨A1, Y1, g1, -, -, g4⟩ := tab_spec U
    obtain rfl : A1 = U.regs := by simpa using pure_inj (g1.symm.trans (tabsRegs_eq [U]))
    obtain ⟨V, hV, -, -, s1, s2⟩ := g4 rs.toList [] (by rw [hr]; simp [hsz])
    rw [List.append_nil] at hV
    dsimp only
    rw [hV]
    simp only [pure_bind]
    exact Runs.pure ⟨U, hQ, s1, s2⟩

theorem Cols.shapeEq_append : ∀ {c1 d1 : Cols} (c2 d2 : Cols), Cols.shapeEq c1 d1 = true →
    Cols.shapeEq (c1 ++ c2) (d1 ++ d2) = Cols.shapeEq c2 d2
  | [], [], _, _, _ => by rw [List.nil_append, List.nil_append]
  | c :: c1, d :: d1, c2, d2, h => by
    simp only [Cols.shapeEq, Bool.and_eq_true] at h
    simp only [List.cons_append, Cols.shapeEq, h.1, Bool.true_and]; exact Cols.shapeEq_append c2 d2 h.2
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [Cols.shapeEq] at h

/-- **Two column lists of one side of `A` have one shape** and as many registers, whatever their paths and registers:
    so `closedB`'s test passes on every table of the objects. -/
theorem ColsOf.shapeEq : ∀ (A : Obj) {x y : Cols}, ColsOf A x → ColsOf A y →
    Cols.shapeEq x y = true ∧ (Cols.regs x).length = (Cols.regs y).length
  | .atom t, _, _, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩ => by simp [Cols.shapeEq, Col.shapeEq, Cols.regs, Col.regs]
  | .prod a b, _, _, ⟨c1, c2, rfl, h1, h2⟩, ⟨d1, d2, rfl, k1, k2⟩ => by
    obtain ⟨e1, l1⟩ := ColsOf.shapeEq a h1 k1
    obtain ⟨e2, l2⟩ := ColsOf.shapeEq b h2 k2
    rw [Cols.shapeEq_append c2 d2 e1, Cols.regs_append, Cols.regs_append]; simp [e2, l1, l2]
  | .arr b, _, _, ⟨_, _, _, _, _, rfl, hf⟩, ⟨_, _, _, _, _, rfl, hg⟩
  | .set b, _, _, ⟨_, _, _, _, _, rfl, hf⟩, ⟨_, _, _, _, _, rfl, hg⟩
  | .nonEmpty b, _, _, ⟨_, _, _, _, _, rfl, hf⟩, ⟨_, _, _, _, _, rfl, hg⟩ => by
    obtain ⟨e, l⟩ := ColsOf.shapeEq b hf hg
    simp [Cols.shapeEq, Col.shapeEq, Cols.regs, Col.regs, e, l]
  | .sum a b, _, _, hx, hy => by
    simp only [ColsOf] at hx hy
    cases hb : Obj.band a b with
    | some t =>
      simp only [hb] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
      simp [Cols.shapeEq, Col.shapeEq, Cols.regs, Col.regs]
    | none =>
      simp only [hb] at hx hy
      obtain ⟨_, _, x1, y1, rfl, ha, hb1⟩ := hx; obtain ⟨_, _, x2, y2, rfl, ka, kb⟩ := hy
      obtain ⟨e1, l1⟩ := ColsOf.shapeEq a ha ka; obtain ⟨e2, l2⟩ := ColsOf.shapeEq b hb1 kb
      simp [Cols.shapeEq, Col.shapeEq, Cols.regs, Col.regs, e1, e2, l1, l2]
  | .one, _, _, rfl, rfl => by simp [Cols.shapeEq, Cols.regs]
  | .fix _, _, _, h, _ => h.elim

/-- `iteFlat`'s width check of a table `T` against `ks`, `vs`: as many key and value columns, as many registers. -/
def IteFits (ks vs : Cols) (T : TabB) : Prop :=
  T.key.length = ks.length ∧ T.val.length = vs.length ∧ (Cols.regs (T.key ++ T.val)).length = (Cols.regs (ks ++ vs)).length

/-- A table of the shapes `ks`, `vs` fits them. -/
theorem IteFits.of_shape {ks vs : Cols} {T : TabB} (h1 : Cols.shape T.key = Cols.shape ks)
    (h2 : Cols.shape T.val = Cols.shape vs) : IteFits ks vs T := by
  have e : Cols.shape (T.key ++ T.val) = Cols.shape (ks ++ vs) := by
    simp only [Cols.shape_eq_map, List.map_append] at h1 h2 ⊢; rw [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg List.length ((Cols.shape_eq_map _).symm.trans (h1.trans (Cols.shape_eq_map _)))
  · simpa using congrArg List.length ((Cols.shape_eq_map _).symm.trans (h2.trans (Cols.shape_eq_map _)))
  · rw [← Cols.regs_shape (T.key ++ T.val), e, Cols.regs_shape]

/-- A table of the columns of `A`, `B` fits any `ks`, `vs` of them. -/
theorem IteFits.of_colsOf {A B : Obj} {ks vs : Cols} {T : TabB} (hks : ColsOf A ks) (hvs : ColsOf B vs)
    (h1 : ColsOf A T.key) (h2 : ColsOf B T.val) : IteFits ks vs T := by
  refine ⟨by rw [ColsOf.length_eq h1, ColsOf.length_eq hks], by rw [ColsOf.length_eq h2, ColsOf.length_eq hvs], ?_⟩
  simp only [Cols.regs_append, List.length_append, (ColsOf.shapeEq A h1 hks).2, (ColsOf.shapeEq B h2 hvs).2]

/-- Fitting survives a rebuild of equal shape. -/
theorem IteFits.shape {ks vs : Cols} {T V : TabB} (h : IteFits ks vs T) (h1 : Cols.shape V.key = Cols.shape T.key)
    (h2 : Cols.shape V.val = Cols.shape T.val) : IteFits ks vs V :=
  let ⟨a, b, c⟩ := IteFits.of_shape h1 h2
  ⟨a.trans h.1, b.trans h.2.1, c.trans h.2.2⟩

/-- `iteFlat`'s width check holds of a branch answering a table that fits `ks`, `vs`; it answers that many words
    and the count. -/
theorem Runs.iteFlat {c : Nat} {ks vs : Cols} {b : Bld TabB} (hb : Runs I (IteFits ks vs) b) :
    Runs I (fun r => r.size = (Cols.regs (ks ++ vs)).length + 1) (Plan.iteFlat c ks vs (Cols.regs (ks ++ vs)).length b) := by
  unfold Plan.iteFlat
  refine hb.bind fun T ⟨hk, hv, hw⟩ => ?_
  rw [regsOf_eq, pure_bind]
  split
  · exact Runs.pure (by simp [hw, Nat.add_comm])
  · rename_i h; simp [hk, hv, hw] at h

/-- **`BranchRuns` of any branch** `t` that runs answering a table fitting `ks`, `vs` and is typed above any `m`:
    `iteFlat` wraps it in `funT []`, whose `Runs.funT` and `Typed.funT` need nothing of `t`'s registers. -/
theorem BranchRuns.of {ks vs : Cols} {t : Bld TabB} (hb : Runs I (IteFits ks vs) t)
    (ht : ∀ m, Typed m (fun _ => True) t) : BranchRuns I ks vs t := by
  intro c n fg1 pre
  obtain ⟨re, ⟨je, n', fs2, gs2, pre2⟩, hr, hg, hp, -⟩ := Runs.iteFlat (c := c)
    ((Runs.funT (Ts := []) (fun _ _ => hb) fun m _ _ => ht m).mono fun _ ⟨_, q, v1, v2⟩ => q.shape v1 v2)
    (#[], n, fg1.1, fg1.2, pre)
  simp only at hp; subst hp
  obtain ⟨-, fa, -, f1, -⟩ := Typed.iteFlat (m := 0) (c := c) (ks := ks) (vs := vs)
    (w := (Cols.regs (ks ++ vs)).length) (Typed.funT (fun a ha => by simp at ha) fun _ _ =>
      (ht 0).mono fun _ _ a _ => Nat.zero_le a)
    _ _ _ _ _ _ _ (Nat.zero_le _) hr
  exact ⟨re, je, n', (fs2, gs2), hr, ⟨fa, f1⟩, hg⟩

/-- **`BranchRuns` of a plan function** `funT Ts b`: `b` runs on every tables of `Ts`' shapes, answering a table of the
    shapes `ks`, `vs`, and is typed above any `m` and never spliced (`Typed.funTNS`). -/
theorem BranchRuns.funT {ks vs : Cols} {Ts : List TabB} {b : List TabB → Bld TabB}
    (hb : ∀ Us, Us.map (fun U => (Cols.shape U.key, Cols.shape U.val)) =
      Ts.map (fun T => (Cols.shape T.key, Cols.shape T.val)) →
      Runs I (fun U => Cols.shape U.key = Cols.shape ks ∧ Cols.shape U.val = Cols.shape vs) (b Us))
    (ht : ∀ m Us, AllGe m (Us.flatMap TabB.regs) → Typed m (fun _ => True) (b Us))
    (hns : ∀ Us n (fg : Array Fun × Array Fun) U s',
      (b Us).run (#[], n, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, s') →
      spliceable s'.1 = false) :
    BranchRuns I ks vs (funT Ts b) :=
  BranchRuns.of ((Runs.funT hb ht).mono fun _ ⟨_, q, v1, v2⟩ => IteFits.of_shape (v1.trans q.1) (v2.trans q.2))
    fun m => (Typed.funTNS (ht m) hns).mono fun _ _ => trivial

/-- **`BranchRuns` of a `compGroupsT` branch**: its body `b` runs at every pair of tables of `R1`'s, `S1`'s shapes and
    any groups, answering a table of `R`'s key and `S`'s value shape, and is typed and never spliced (as
    `compFromWithB_builds` asks of it). -/
theorem BranchRuns.compGroupsT {R1 S1 : TabB} {x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    {b : TabB → TabB → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat → Bld TabB}
    (hb : ∀ R S y, Cols.shape R.key = Cols.shape R1.key → Cols.shape R.val = Cols.shape R1.val →
      Cols.shape S.key = Cols.shape S1.key → Cols.shape S.val = Cols.shape S1.val →
      Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val) (b R S y))
    (ht : ∀ m R S y, AllGe m R.regs → AllGe m S.regs → AllGe m (reg8 y) →
      Typed m (fun U => AllGe m U.regs) (b R S y))
    (hns : ∀ R S y n (fg : Array Fun × Array Fun) U s',
      (b R S y).run (#[], n, fg.1, fg.2, fun _ => Pure.pure none) = .ok (U, s') →
      spliceable s'.1 = false) :
    BranchRuns I R1.key S1.val (compGroupsT R1 S1 x b) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  unfold Plan.compGroupsT
  refine BranchRuns.funT (fun Us hsh => ?_) (fun m Us hU =>
    (Typed.compGroupsBody (fun R S y hR hS hy => ht m R S y hR hS hy) hU).mono fun _ _ => trivial)
    (compGroupsBody_ns hns)
  rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨G, _ | ⟨H, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at hsh
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, -⟩, ⟨a6, -⟩, -⟩ := hsh
  obtain ⟨es, hG, hl⟩ := Cols.shape_atoms (p := "") (t := .i64) (es := [p, g]) a5
  obtain ⟨fs, hH, hl'⟩ := Cols.shape_atoms (p := "") (t := .i64) (es := [f, cR, cS, w]) a6
  rcases es with _ | ⟨p', _ | ⟨g', _ | ⟨_, _⟩⟩⟩ <;> simp at hl
  rcases fs with _ | ⟨f', _ | ⟨cR', _ | ⟨cS', _ | ⟨w', _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hl'
  simp only [Plan.compGroupsBody, hG, hH, List.map_cons, List.map_nil]
  exact (hb R S _ a1 a2 a3 a4).mono fun U ⟨u1, u2⟩ => ⟨u1.trans a1, u2.trans a4⟩

/-- **G2 (`CompLoopRuns`) from the loop body's run**: `compLoopBody` runs on every tables of the shapes of `A0`, `C`,
    `R`, `S`, answering `R`'s key and `S`'s value shape. -/
theorem CompLoopRuns.of_runs {C R S : TabB}
    (hb : ∀ A0, Cols.shape A0.key = Cols.shape R.key → Cols.shape A0.val = Cols.shape S.val →
      ∀ Us, Us.map (fun U => (Cols.shape U.key, Cols.shape U.val)) =
      [A0, C, R, S].map (fun T => (Cols.shape T.key, Cols.shape T.val)) →
      Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val) (compLoopBody Us)) :
    CompLoopRuns I C R S := fun A0 c n fg1 h0k h0v =>
  BranchRuns.funT (hb A0 h0k h0v) (fun _ _ hU => (Typed.compLoopBody hU).mono fun _ _ => trivial)
    (fun Us n fg U s' h => compLoopBody_ns Us n fg U s' h) c n fg1 (fun _ => Pure.pure none)

/-! ### `Runs` of the builders `compFromB` is made of: each answers its shape, from no premise but shapes -/

theorem Runs.ctorB (tag : Nat) (objs scal : Array Nat) : Runs I (fun _ => True) (Plan.ctorB tag objs scal) := Runs.emit1 _

theorem Runs.projB (x tag i : Nat) (t : Ty) : Runs I (fun _ => True) (Plan.projB x tag i t) := Runs.emit1 _

theorem Runs.posB : Runs I (fun _ => True) Plan.posB := Runs.lit _

theorem Runs.srcB (n x : Nat) : Runs I (fun _ => True) (Plan.srcB n x) := Runs.ctorB _ _ _

theorem Runs.foldlM {α β : Type} {P : β → Prop} {f : β → α → Bld β} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, P b → Runs I P (f b a)) → ∀ init, P init → Runs I P (l.foldlM f init)
  | [], _, _, hi => by rw [List.foldlM_nil]; exact Runs.pure hi
  | a :: l, hf, init, hi => by
    rw [List.foldlM_cons]
    exact (hf a (List.mem_cons_self ..) init hi).bind fun b hb =>
      Runs.foldlM l (fun a ha => hf a (List.mem_cons_of_mem _ ha)) b hb

theorem Runs.foldrM {α β : Type} {P : β → Prop} {f : α → β → Bld β} (l : List α)
    (hf : ∀ a ∈ l, ∀ b, P b → Runs I P (f a b)) (init : β) (hi : P init) : Runs I P (l.foldrM f init) :=
  Runs.foldlM l.reverse (fun a ha b hb => hf a (List.mem_reverse.1 ha) b hb) init hi

/-- `mapM` answers, under `g`, what each element is under `h`: every element's answer under `g` is its own under `h`. -/
theorem Runs.mapM {α β γ : Type} {f : α → Bld β} {g : β → γ} {h : α → γ} :
    ∀ {l : List α}, (∀ a ∈ l, Runs I (fun b => g b = h a) (f a)) → Runs I (fun bs => bs.map g = l.map h) (l.mapM f)
  | [], _ => Runs.pure rfl
  | a :: l, hf => by
    rw [List.mapM_cons]
    exact (hf a (List.mem_cons_self ..)).bind fun b hb =>
      (Runs.mapM fun a ha => hf a (List.mem_cons_of_mem _ ha)).bind fun bs hbs => Runs.pure (by simp [hb, hbs])

theorem Runs.listB (rs : List Nat) : Runs I (fun _ => True) (Plan.listB rs) := by
  unfold Plan.listB
  exact (Runs.ctorB _ _ _).bind fun l _ => Runs.foldrM rs (fun _ _ _ _ => Runs.ctorB _ _ _) l trivial

theorem Runs.block {Q : Array Nat → Prop} {b : Bld (Array Nat)} (hb : Runs I Q b) :
    Runs I (fun p : List Instr × Array Nat => Q p.2) (Plan.block b) := fun ⟨is, n, fs, gs, pre⟩ => by
  obtain ⟨r, ⟨is', n', fs', gs', pre'⟩, e, g, hp, q⟩ := hb (#[], n, fs, gs, pre)
  exact ⟨_, _, block_ok e, g, hp, q⟩

/-- `ite` of two branches whose blocks run, each answering `k` registers. -/
theorem Runs.ite_of_block {c k : Nat} {t e : Bld (Array Nat)}
    (ht : Runs I (fun p : List Instr × Array Nat => p.2.size = k) (Plan.block t))
    (he : Runs I (fun p : List Instr × Array Nat => p.2.size = k) (Plan.block e)) :
    Runs I (fun r => r.size = k) (Plan.ite c t e) := fun ⟨is, n, fs, gs, pre⟩ => by
  obtain ⟨⟨ti, rt⟩, ⟨is₁, n₁, fs₁, gs₁, pre₁⟩, e1, g1, hp1, q1⟩ := ht (is, n, fs, gs, pre)
  obtain ⟨⟨ei, re⟩, ⟨is₂, n₂, fs₂, gs₂, pre₂⟩, e2, g2, hp2, q2⟩ := he (is₁, n₁, fs₁, gs₁, pre₁)
  simp only at q1 q2
  have hs : rt.size = re.size := q1.trans q2.symm
  refine ⟨(List.range' n₂ rt.size).toArray, (is₂.push (.ite c ti rt ei re), n₂ + rt.size, fs₂, gs₂, pre₂), ?_,
    g1.trans g2, hp2.trans hp1, by simp [q1]⟩
  simp [Plan.ite, StateT.run_bind, e1, e2, ok_bind, hs, emit_ok]

/-- `ite` of two branches answering `k` registers each. -/
theorem Runs.ite {c k : Nat} {t e : Bld (Array Nat)} (ht : Runs I (fun r => r.size = k) t)
    (he : Runs I (fun r => r.size = k) e) : Runs I (fun r => r.size = k) (Plan.ite c t e) :=
  Runs.ite_of_block (Runs.block ht) (Runs.block he)

theorem Runs.constB (n fill : Nat) : Runs I (fun _ => True) (Plan.constB n fill) := by
  unfold Plan.constB
  exact (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => Runs.call1 _ (by rfl)

theorem Runs.wordsB (n : Nat) (w : UInt64) : Runs I (fun _ => True) (Plan.wordsB n w) := by
  unfold Plan.wordsB; exact (Runs.lit _).bind fun _ _ => Runs.constB _ _

theorem Runs.gatherB (m ix n x : Nat) : Runs I (fun _ => True) (Plan.gatherB m ix n x) := Runs.call1 _ (by rfl)

theorem Runs.scatterB (op : Kernel.Op) (rows dst x cells : Nat) (fill : UInt64) :
    Runs I (fun _ => True) (Plan.scatterB op rows dst x cells fill) := by
  unfold Plan.scatterB
  exact (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => Runs.call1 _ (by rfl)

theorem Runs.mapB (op : Kernel.Op) (n a b : Nat) (t s : QAtomicType) (pre post : List (Kernel.Op × UInt64)) :
    Runs I (fun _ => True) (Plan.mapB op n a b t s pre post) := by
  unfold Plan.mapB
  exact (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.ctorB _ _ _).bind fun _ _ => (Runs.srcB _ _).bind fun _ _ =>
    (Runs.srcB _ _).bind fun _ _ => (Runs.listB _).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.callK _ _).bind fun r hr =>
      (Runs.nth _ (by rw [hr]; decide)).mono fun _ _ => trivial

/-- `kscan` answers its column and its fold. -/
theorem Runs.scanB (op : Kernel.Op) (t : QAtomicType) (n : Nat) (seg : Option Nat) (es : List Nat) :
    Runs I (fun r => 2 ≤ r.size) (Plan.scanB op t n seg es) := by
  unfold Plan.scanB
  cases seg <;> dsimp only <;> exact (Runs.ctorB _ _ _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
      (Runs.lit _).bind fun _ _ => (Runs.mapM (g := fun _ => ()) (h := fun _ => ()) fun _ _ =>
        (Runs.srcB _ _).mono fun _ _ => rfl).bind fun _ _ => (Runs.listB _).bind fun _ _ =>
      (Runs.listB _).bind fun _ _ => (Runs.listB _).bind fun _ _ =>
        (Runs.callK _ _).mono fun r hr => by rw [hr]; decide

theorem Runs.lastB (n fold : Nat) (d : USize) : Runs I (fun _ => True) (Plan.lastB n fold d) := by
  unfold Plan.lastB
  exact (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
    (Runs.ite (k := 1) ((Runs.lit _).bind fun _ _ => Runs.pure rfl) ((Runs.projB _ _ _ _).bind fun _ _ =>
      (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
        Runs.pure rfl)).bind fun r hr => (Runs.nth _ (by omega)).mono fun _ _ => trivial

theorem Runs.sortedB : ∀ (l : Nat) (ks : List (Nat × Nat)), Runs I (fun _ => True) (Plan.sortedB l ks)
  | _, [] => by unfold Plan.sortedB; exact Runs.pure trivial
  | l, (k, _) :: ks => by
    unfold Plan.sortedB
    exact (Runs.projB _ _ _ _).bind fun _ _ => (Runs.ctorB _ _ _).bind fun _ _ => (Runs.projB _ _ _ _).bind
      fun b _ => (Runs.sortedB b ks).bind fun _ _ => Runs.pure trivial

theorem Runs.seenB (n : Nat) (es : List Nat) : Runs I (fun _ => True) (Plan.seenB n es) := by
  unfold Plan.seenB
  exact (Runs.listB _).bind fun _ _ => (Runs.callK _ _).bind fun kg hkg =>
    (Runs.nth _ (by rw [hkg]; decide)).bind fun _ _ => (Runs.wordsB _ _).bind fun _ _ =>
    (Runs.scanB _ _ _ _ _).bind fun _ hr => (Runs.nth _ (by omega)).bind fun _ _ =>
    (Runs.lastB _ _ _).bind fun _ _ => (Runs.nth _ (by rw [hkg]; decide)).bind fun _ _ => Runs.pure trivial

/-- A `mapM` of `ctorB`s over pairs, as `keysB` and `ascSeenOnB` lay out their keys. -/
theorem Runs.ctorPairs (ks : List (Nat × Nat)) :
    Runs I (fun _ => True) (ks.mapM fun p => match p with | (k, e) => Plan.ctorB 0 #[k, e] #[]) :=
  (Runs.mapM (g := fun _ => ()) (h := fun _ => ()) fun a _ => by
    obtain ⟨k, e⟩ := a; exact (Runs.ctorB _ _ _).mono fun _ _ => rfl).mono fun _ _ => trivial

mutual
theorem Runs.keysB (n : Nat) : ∀ c : Col, Runs I (fun _ => True) (Plan.keysB n c)
  | .sum _ tag x y => by
    unfold Plan.keysB
    exact (Runs.lit _).bind fun _ _ => (Runs.ctorB _ _ _).bind fun _ _ => (Runs.keysL n x).bind fun _ _ =>
      (Runs.keysL n y).bind fun _ _ => Runs.pure trivial
  | .atom _ t e => by
    unfold Plan.keysB
    exact (Runs.lit _).bind fun _ _ => (Runs.ctorB _ _ _).bind fun _ _ => Runs.pure trivial
  | .arr _ m lo hi f => by
    unfold Plan.keysB
    exact (Runs.keysL m f).bind fun ks _ => (Runs.ctorPairs ks).bind fun _ _ => (Runs.listB _).bind fun _ _ =>
      (Runs.ctorB _ _ _).bind fun _ _ => Runs.posB.bind fun _ _ => Runs.pure trivial
theorem Runs.keysL (n : Nat) : ∀ cs : Cols, Runs I (fun _ => True) (Plan.keysL n cs)
  | [] => by unfold Plan.keysL; exact Runs.pure trivial
  | c :: cs => by
    unfold Plan.keysL
    exact (Runs.keysB n c).bind fun _ _ => (Runs.keysL n cs).bind fun _ _ => Runs.pure trivial
end

theorem Runs.ascSeenOnB (n : Nat) (cs : Cols) : Runs I (fun _ => True) (Plan.ascSeenB.ascSeenOnB n cs) := by
  unfold Plan.ascSeenB.ascSeenOnB
  refine (Runs.keysL n cs).bind fun ks _ => (Runs.ctorPairs ks).bind fun _ _ => (Runs.listB _).bind fun _ _ =>
    (Runs.callK _ _).bind fun sp hsp => (Runs.nth _ (by rw [hsp]; decide)).bind fun _ _ =>
    (Runs.sortedB _ _).bind fun _ _ => (Runs.seenB _ _).bind fun r _ => ?_
  obtain ⟨k, g, f⟩ := r
  exact (Runs.nth _ (by rw [hsp]; decide)).bind fun _ _ => Runs.pure trivial

/-- `funV` runs when its body runs on every count, values of `X`'s shape and tables of `Ts`' shapes, and is typed
    there. -/
theorem Runs.funV {n : Nat} {X : Cols} {Ts : List TabB} {Q : TabB → Prop} {b : Nat → Cols → List TabB → Bld TabB}
    (hb : ∀ n' X' Ts', Cols.shape X' = Cols.shape X → Ts'.map (fun U => (Cols.shape U.key, Cols.shape U.val)) =
      Ts.map (fun T => (Cols.shape T.key, Cols.shape T.val)) → Runs I Q (b n' X' Ts'))
    (ht : ∀ m n' X' Ts', m ≤ n' → AllGe m (Cols.regs X') → AllGe m (Ts'.flatMap TabB.regs) →
      Typed m (fun _ => True) (b n' X' Ts')) :
    Runs I (fun V => ∃ U, Q U ∧ Cols.shape V.key = Cols.shape U.key ∧ Cols.shape V.val = Cols.shape U.val)
      (Plan.funV n X Ts b) := by
  unfold Plan.funV
  refine Runs.funT (fun Us hsh => ?_) fun m Us hUs => ?_
  · match Us, hsh with
    | T :: Us, h =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      exact hb T.n T.key Us h.1.1 h.2
    | [], h => simp at h
  · match Us, hUs with
    | T :: Us, h =>
      exact ht m T.n T.key Us (h _ (by simp [TabB.regs]))
        (fun a ha => h a (by simp [TabB.regs, Cols.regs_append, ha]))
        (fun a ha => h a (by simp only [List.flatMap_cons]; exact List.mem_append_right _ ha))
    | [], _ => exact Typed.throw _

/-- The registers of atom columns read off them are the registers they were made of. -/
theorem Runs.atomWords {p : String} {t : QAtomicType} {s : String} :
    ∀ es : List Nat, Runs I (fun r => r = es)
      ((es.map (Col.atom p t ·)).mapM fun | .atom _ _ e => Pure.pure e | _ => (MonadExcept.throw s : Bld Nat))
  | [] => Runs.pure rfl
  | e :: es => by
    rw [List.map_cons, List.mapM_cons]
    exact (Runs.pure (Q := fun x => x = e) rfl).bind fun _ h => (Runs.atomWords es).bind fun _ h' =>
      Runs.pure (by rw [h, h'])

/-- `funW` answers `k` words when its body does on every count and as many words as `ws`, typed there as `Typed.funW`
    asks. -/
theorem Runs.funW {n : Nat} {ws : List Nat} {k : Nat} {b : Nat → List Nat → Bld (Nat × List Nat)}
    {P : Nat → Nat × List Nat → Prop}
    (hb : ∀ n' es, es.length = ws.length → Runs I (fun r => r.2.length = k) (b n' es))
    (ht : ∀ m n' es, m ≤ n' → AllGe m es → Typed m (P m) (b n' es)) :
    Runs I (fun r => r.2.length = k) (Plan.funW n ws b) := by
  unfold Plan.funW
  dsimp only
  refine (Runs.funV (Q := fun U => ∃ xs : List Nat, xs.length = k ∧ U.key = xs.map (Col.atom "" .i64 ·))
    (fun n' X' _ hX _ => ?_) (fun m n' X' _ hn hX _ => ?_)).bind fun T hT => ?_
  · obtain ⟨es, rfl, hl⟩ := Cols.shape_atoms hX
    refine (Runs.atomWords es).bind fun es' he => ?_
    subst he
    refine (hb n' es' (by simpa using hl)).bind fun r hr => ?_
    obtain ⟨m', xs⟩ := r
    exact Runs.pure ⟨xs, hr, rfl⟩
  · exact (Typed.atomWords hX).bind fun es hes => (ht m n' es hn hes).bind fun p _ => by
      obtain ⟨_, _⟩ := p; exact Typed.pure trivial
  · obtain ⟨U, ⟨xs, hl, hU⟩, hk, -⟩ := hT
    rw [hU] at hk
    obtain ⟨es, he, hl'⟩ := Cols.shape_atoms hk
    rw [he]
    exact (Runs.atomWords es).bind fun es' h => Runs.pure (by simp [h, hl', hl])

/-- `funC` answers a column of the shape `C` when its body does on every columns of the shapes of `xs`', typed as
    `Typed.funCOf` asks. -/
theorem Runs.funC {xs : List (Nat × Col)} {C : Col} {b : List (Nat × Col) → Bld (Nat × Col)}
    (hb : ∀ ys, ys.map (fun p => Cols.shape [p.2]) = xs.map (fun p => Cols.shape [p.2]) →
      Runs I (fun p => Col.shape p.2 = C) (b ys))
    (ht : ∀ m ys, (∀ p ∈ ys, m ≤ p.1 ∧ AllGe m (Col.regs p.2)) → Typed m (fun _ => True) (b ys)) :
    Runs I (fun c => Col.shape c = C) (Plan.funC xs b) := by
  unfold Plan.funC
  dsimp only
  refine (Runs.funT (Q := fun U => Cols.shape U.key = [C]) (fun Us hsh => ?_) (fun m Us hU => ?_)).bind
    fun T hT => ?_
  · refine (Runs.mapM (g := fun p : Nat × Col => Cols.shape [p.2]) (h := fun U : TabB => Cols.shape U.key)
      fun U hU => ?_).bind fun ys hys => ?_
    · obtain ⟨c', hk⟩ : ∃ c', U.key = [c'] := by
        have := List.mem_map_of_mem (f := fun U : TabB => (Cols.shape U.key, Cols.shape U.val)) hU
        rw [hsh] at this
        simp only [List.map_map, List.mem_map, Function.comp, Prod.mk.injEq] at this
        obtain ⟨⟨_, c⟩, -, e, -⟩ := this
        obtain ⟨c', h1, -⟩ := Cols.shape_singleton e.symm
        exact ⟨c', h1⟩
      split
      · rename_i c heq; exact Runs.pure (show Cols.shape [c] = Cols.shape U.key by rw [heq])
      · rename_i hne; exact absurd hk (hne c')
    · have e : ys.map (fun p => Cols.shape [p.2]) = xs.map (fun p => Cols.shape [p.2]) := by
        rw [hys]; have := congrArg (List.map Prod.fst) hsh; simpa [List.map_map, Function.comp] using this
      exact (hb ys e).bind fun p hp => by
        obtain ⟨_, c⟩ := p; exact Runs.pure (by simp only [Cols.shape]; rw [hp])
  · refine (Typed.mapM fun T hTm => ?_).bind fun ps hps => (ht m ps hps).bind fun p _ => by
      obtain ⟨_, _⟩ := p; exact Typed.pure trivial
    have hT' : AllGe m T.regs := fun a ha => hU a (List.mem_flatMap.2 ⟨T, hTm, ha⟩)
    try dsimp only
    split
    · rename_i c hk
      exact Typed.pure ⟨hT' _ (by simp [TabB.regs]), fun a ha => hT' a (by simp [TabB.regs, hk, Cols.regs, ha])⟩
    · exact Typed.throw _
  · obtain ⟨U, hU, hk, -⟩ := hT
    rw [hU, Cols.shape_eq_map, List.map_eq_singleton_iff] at hk
    obtain ⟨c, hc, hcs⟩ := hk
    refine Runs.bind (Q := fun p : Nat × Col => Col.shape p.2 = C) ?_ fun p hp => Runs.pure hp
    split
    · rename_i c' heq; rw [hc] at heq; cases heq; exact Runs.pure hcs
    · rename_i hne; exact absurd hc (hne c)

/-- `gatherCols` answers columns of the shape of `cs`, from no premise: induction on `Col.sizes`, as it terminates. -/
theorem Runs.gatherCols (k ix : Nat) : ∀ (n : Nat) (cs : Cols),
    Runs I (fun r => Cols.shape r = Cols.shape cs) (Plan.gatherCols k ix n cs) := by
  intro n cs
  induction hs : Col.sizes cs using Nat.strongRecOn generalizing n cs with
  | _ s ih =>
    unfold Plan.gatherCols
    refine (Runs.mapM (g := Col.shape) (h := fun c => Col.shape c.1) fun x _ => ?_).mono fun bs h => ?_
    · obtain ⟨c, hc⟩ := x
      refine Runs.funC (fun ys hys => ?_) fun m ys hys => ?_
      · rcases ys with _ | ⟨⟨n', c'⟩, _ | ⟨_, _⟩⟩
        · simp at hys
        rotate_left
        · simp at hys
        have hsc : Col.shape c' = Col.shape c := by simpa [Cols.shape] using hys
        cases c' with
        | atom p t e => exact (Runs.gatherB _ _ _ _).bind fun _ _ => Runs.pure (by simpa [Col.shape] using hsc)
        | arr p c' lo hi f =>
          exact (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
            Runs.pure (by simpa [Col.shape] using hsc)
        | sum p tag x y =>
          have hz := Col.size_of_shape hsc
          have hcm := Col.size_le_of_mem hc
          dsimp only
          rw [dif_pos (Nat.le_of_eq hz)]
          simp only [Col.size] at hz
          exact (Runs.gatherB _ _ _ _).bind fun _ _ => (ih _ (by omega) n' x rfl).bind fun x' hx =>
            (ih _ (by omega) n' y rfl).bind fun y' hy =>
              Runs.pure (by rw [← hsc]; simp only [Col.shape, hx, hy])
      · match ys, hys with
        | [(n', .atom p t e)], _ => exact Typed.gatherB.bind fun _ _ => Typed.pure trivial
        | [(n', .arr p c' lo hi f)], _ =>
          exact Typed.gatherB.bind fun _ _ => Typed.gatherB.bind fun _ _ => Typed.pure trivial
        | [(n', .sum p tag x y)], hys =>
          have h1 := hys _ (List.mem_singleton_self _)
          have hx : AllGe m (Cols.regs x) := fun a ha => h1.2 a (by simp [Col.regs, ha])
          have hy : AllGe m (Cols.regs y) := fun a ha => h1.2 a (by simp [Col.regs, ha])
          refine Typed.dite (fun _ => ?_) fun _ => Typed.throw _
          exact Typed.gatherB.bind fun _ _ =>
            (Typed.gatherColsOf (S := [k]) (ix := ix) (.inr (List.mem_singleton_self k)) n' x h1.1 hx).bind
              fun _ _ => (Typed.gatherColsOf (S := [k]) (ix := ix) (.inr (List.mem_singleton_self k)) n' y h1.1
                hy).bind fun _ _ => Typed.pure trivial
        | [], _ => exact Typed.throw _
        | (_, .atom ..) :: _ :: _, _ => exact Typed.throw _
        | (_, .arr ..) :: _ :: _, _ => exact Typed.throw _
        | (_, .sum ..) :: _ :: _, _ => exact Typed.throw _
    · rw [Cols.shape_eq_map, Cols.shape_eq_map, h]
      simp

theorem Runs.ascSeenB (n : Nat) (cs : Cols) : Runs I (fun _ => True) (Plan.ascSeenB n cs) := by
  unfold Plan.ascSeenB
  refine (Runs.funV (Q := fun U => Cols.shape U.key = Cols.shape ([0, 0, 0].map (Col.atom "" .i64 ·)))
    (fun n' X' _ _ _ => ?_) (fun m n' X' _ hn hX _ => (Typed.ascSeenBody X' hn hX).mono fun _ _ => trivial)).bind
    fun T hT => ?_
  · refine (Runs.ascSeenOnB n' X').bind fun r _ => ?_
    obtain ⟨k, g, f, p⟩ := r
    exact Runs.pure (by simp [Cols.shape, Col.shape])
  · obtain ⟨U, hU, hk, -⟩ := hT
    obtain ⟨es, he, hl⟩ := Cols.shape_atoms (hk.trans hU)
    rcases es with _ | ⟨g, _ | ⟨f, _ | ⟨p, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hl
    simp only [he, List.map_cons, List.map_nil]
    exact Runs.pure trivial

theorem Runs.guard (c : Nat) (msg : String) (args : Array Nat) : Runs I (fun _ => True) (Plan.guard c msg args) := by
  unfold Plan.guard discard
  exact (Runs.ite (k := 0) (Runs.pure rfl) ((Runs.emit _ _).bind fun _ _ => Runs.pure rfl)).bind fun _ _ =>
    Runs.pure trivial

theorem Runs.nubBoundB (n : Nat) : Runs I (fun _ => True) (Plan.nubBoundB n) := by
  unfold Plan.nubBoundB
  exact (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => Runs.guard _ _ _

theorem Runs.nubB (n : Nat) (cs : Cols) : Runs I (fun r => Cols.shape r.2 = Cols.shape cs) (Plan.nubB n cs) := by
  unfold Plan.nubB Plan.nubFunB
  refine (Runs.nubBoundB n).bind fun _ _ => ?_
  refine (Runs.funV (Q := fun U => Cols.shape U.key = Cols.shape cs) (fun n' X' _ hX _ => ?_)
    (fun m n' X' _ hn hX _ => (Typed.nubBody X' hn hX).mono fun _ _ => trivial)).bind fun T hT => Runs.pure ?_
  · refine (Runs.ascSeenB n' X').bind fun r _ => ?_
    obtain ⟨k, g, f, p⟩ := r
    exact (Runs.gatherB _ _ _ _).bind fun q _ => (Runs.gatherCols k q n' X').bind fun _ h => Runs.pure (h.trans hX)
  · obtain ⟨U, hU, hk, -⟩ := hT; exact hk.trans hU

theorem Runs.canonT (T : TabB) :
    Runs I (fun U => Cols.shape U.key = Cols.shape T.key ∧ Cols.shape U.val = Cols.shape T.val) (Plan.canonT T) := by
  unfold Plan.canonT
  refine (Runs.nubB T.n (T.key ++ T.val)).bind fun r hr => ?_
  obtain ⟨k, cs⟩ := r
  refine Runs.pure ?_
  simp only [Cols.shape_eq_map, List.map_append] at hr ⊢
  have hl : (T.key.map Col.shape).length = T.key.length := List.length_map ..
  exact ⟨by rw [List.map_take, hr, List.take_left' hl], by rw [List.map_drop, hr, List.drop_left' hl]⟩

theorem Runs.prefixB (op : Kernel.Op) (n a : Nat) : Runs I (fun _ => True) (Plan.prefixB op n a) := by
  unfold Plan.prefixB
  refine (Runs.funW (k := 1) (P := fun m r => m ≤ r.1 ∧ AllGe m r.2) (fun n' es hl => ?_) fun m n' es hn hes => ?_).bind fun q hq => ?_
  · match es, hl with
    | [a'], _ =>
      exact (Runs.wordsB _ _).bind fun _ _ => (Runs.scanB _ _ _ _ _).bind fun r hr =>
        (Runs.nth _ (by omega)).bind fun _ _ => (Runs.lastB _ _ _).bind fun _ _ =>
        (Runs.nth _ (by omega)).bind fun _ _ => Runs.pure rfl
    | [], h | _ :: _ :: _, h => exact absurd h (by simp)
  · rcases es with _ | ⟨a', _ | ⟨_, _⟩⟩
    · exact Typed.throw _
    · have ha' : m ≤ a' := hes a' (by simp)
      exact Typed.wordsB.bind fun z hz => (Typed.scanB hn (fun s hs => by cases hs; exact hz)
        (by intro a ha; simp at ha; omega)).bind fun r hr => (Typed.nth hr 1 _).bind fun f hf =>
        (Typed.lastB hn hf 0).bind fun l hl => (Typed.nth hr 0 _).bind fun q hq =>
        Typed.pure ⟨hl, fun _ h => by simp at h; omega⟩
    · exact Typed.throw _
  · obtain ⟨l, es⟩ := q
    match es, hq with
    | [P], _ => exact Runs.pure trivial
    | [], h | _ :: _ :: _, h => exact absurd h (by simp)

theorem Runs.expandB (K w : Nat) : Runs I (fun _ => True) (Plan.expandB K w) := by
  unfold Plan.expandB
  refine (Runs.funW (k := 2) (P := fun m r => m ≤ r.1 ∧ AllGe m r.2) (fun n' es hl => ?_) fun m n' es hn hes => ?_).bind fun q hq => ?_
  · match es, hl with
    | [w'], _ =>
      refine (Runs.prefixB _ _ _).bind fun q _ => ?_
      obtain ⟨P, T⟩ := q
      exact (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
        (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => Runs.posB.bind fun _ _ => Runs.posB.bind fun _ _ =>
        (Runs.scatterB _ _ _ _ _ _).bind fun _ _ => (Runs.prefixB _ _ _).bind fun _ _ =>
        (Runs.gatherB _ _ _ _).bind fun _ _ => Runs.posB.bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
        (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => Runs.pure rfl
    | [], h | _ :: _ :: _, h => exact absurd h (by simp)
  · match es, hes with
    | [w'], hes =>
      have hw' : m ≤ w' := hes w' (by simp)
      refine (Typed.prefixB hn hw').bind fun p hp => ?_
      obtain ⟨P, Tr⟩ := p
      obtain ⟨hP, hTr⟩ := hp
      dsimp only at hP hTr ⊢
      refine (Typed.lit _).bind fun c hc => ?_
      refine (Typed.call1 (by intro a ha; simp at ha; omega)).bind fun T1 hT1 => ?_
      refine (Typed.mapB hn hP hw').bind fun o ho => ?_
      refine Typed.posB.bind fun pa hpa => Typed.posB.bind fun pb hpb => Typed.scatterB.bind fun s hs => ?_
      refine (Typed.prefixB hT1 hs).bind fun q hq => Typed.gatherB.bind fun G hG => ?_
      refine Typed.posB.bind fun pc hpc => Typed.gatherB.bind fun g hg => ?_
      exact (Typed.mapB hTr hpc hg).bind fun u hu => Typed.pure ⟨hTr, by simp [AllGe]; exact ⟨hG, hu⟩⟩
    | [], _ | _ :: _ :: _, _ => exact Typed.throw _
  · obtain ⟨T, es⟩ := q
    match es, hq with
    | [G, u], _ => exact Runs.pure trivial
    | [], h | [_], h | _ :: _ :: _ :: _, h => exact absurd h (by simp)

theorem Runs.compW (nr N p K : Nat) {ws : List Nat} (hl : ws.length = 4) :
    Runs I (fun r => r.2.length = 2) (Plan.compW nr N p K ws) := by
  unfold Plan.compW
  match ws, hl with
  | [f, cR, cS, w], _ =>
    refine (Runs.expandB K w).bind fun q _ => ?_
    obtain ⟨T, G, u⟩ := q
    exact (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
      (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
      (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
      (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
      (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
      (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.constB _ _).bind fun _ _ =>
      (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => Runs.pure rfl

/-- **`compFromB` runs**, answering `R`'s key and `S`'s value shape, at any tables and group registers. -/
theorem Runs.compFromB (R S : TabB) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
      (Plan.compFromB R S x) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  unfold Plan.compFromB
  dsimp only
  refine (Runs.funW (k := 2) (fun n' es hl => Runs.compW R.n N p n' (by simpa using hl))
    fun m n' es hn hes => Typed.compW R.n N p hn hes).bind fun q hq => ?_
  obtain ⟨T, es⟩ := q
  match es, hq with
  | [iR, iS], _ =>
    exact (Runs.gatherCols T iR R.n R.key).bind fun _ hks => (Runs.gatherCols T iS S.n S.val).bind fun _ hvs =>
      (Runs.canonT _).mono fun _ h => ⟨h.1.trans hks, h.2.trans hvs⟩
  | [], h | [_], h | _ :: _ :: _ :: _, h => exact absurd h (by simp)

/-! ### `Runs` toward `compCutBlocksB` (item E9c-j 2) -/

/-- `loop` of a round answering as many state registers as `init`, at every register count. -/
theorem Runs.loop {k : Nat} {init : Array Nat} {msg : String} {b : Array Nat → Bld (Array Nat × Nat)}
    (hb : ∀ n, Runs I (fun p => p.1.size = init.size) (b (List.range' n init.size).toArray)) :
    Runs I (fun r => r.size = init.size) (Plan.loop k init msg b) := fun ⟨is, n, fs, gs, pre⟩ => by
  obtain ⟨⟨out, d⟩, ⟨is', n', fs', gs', pre'⟩, e, g, hp, q⟩ := hb n (#[], n + init.size, fs, gs, pre)
  simp only at q
  refine ⟨(List.range' n init.size).toArray, (is.push (.loop k init is'.toList out d msg), n + init.size, fs', gs', pre'),
    ?_, g, hp, by simp⟩
  simp [Plan.loop, StateT.run_bind, StateT.run_get, StateT.run_monadLift, liftM, monadLift_self,
    Functor.map, Except.map] at e ⊢
  simp only [e, Bind.bind, Except.bind, q, ↓reduceIte]
  show ((set (is, n, fs', gs', pre') : Bld PUnit) >>= fun _ => Plan.emit _ init.size).run (is, n, fs, gs, pre) = _
  rw [StateT.run_bind, StateT.run_set]
  simp [emit_ok]

theorem Runs.u64B (s : Nat) : Runs I (fun _ => True) (Plan.u64B s) := Runs.call1 _ (by rfl)

theorem Runs.mapWB (op : Kernel.Op) (n a b : Nat) (ps : List (Kernel.Op × Nat)) :
    Runs I (fun _ => True) (Plan.mapWB op n a b ps) := by
  unfold Plan.mapWB
  exact (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.ctorB _ _ _).bind fun _ _ => (Runs.srcB _ _).bind fun _ _ =>
    (Runs.srcB _ _).bind fun _ _ => (Runs.listB _).bind fun _ _ => (Runs.listB _).bind fun _ _ =>
    (Runs.mapM (g := fun _ => ()) (h := fun _ => ()) fun a _ => by
      obtain ⟨o, w⟩ := a; exact (Runs.lit _).bind fun _ _ => (Runs.ctorB _ _ _).mono fun _ _ => rfl).bind fun _ _ =>
    (Runs.listB _).bind fun _ _ => (Runs.callK _ _).bind fun r hr =>
      (Runs.nth _ (by rw [hr]; decide)).mono fun _ _ => trivial

theorem Runs.clampB (n x c : Nat) : Runs I (fun _ => True) (Plan.clampB n x c) := by
  unfold Plan.clampB
  exact (Runs.lit _).bind fun _ _ => (Runs.u64B _).bind fun _ _ => Runs.mapWB _ _ _ _ _

theorem Runs.compCutsB (bound n : Nat) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Runs I (fun _ => True) (Plan.compCutsB bound n x) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  unfold Plan.compCutsB
  dsimp only
  refine (Runs.prefixB _ _ _).bind fun q _ => ?_
  obtain ⟨P, l⟩ := q
  exact (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    Runs.posB.bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
    (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
    (Runs.prefixB _ _ _).bind fun q _ => by
      obtain ⟨Iv, last⟩ := q
      exact (Runs.scatterB _ _ _ _ _ _).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
        (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.gatherB _ _ _ _).bind fun _ _ =>
        Runs.pure trivial

theorem Runs.ite1{c : Nat} {t e : Bld Nat} (ht : Runs I (fun _ => True) t) (he : Runs I (fun _ => True) e) :
    Runs I (fun _ => True) (Plan.ite1 c t e) := by
  unfold Plan.ite1
  exact (Runs.ite (k := 1) (ht.bind fun _ _ => Runs.pure rfl) (he.bind fun _ _ => Runs.pure rfl)).bind fun _ hr =>
    (Runs.nth _ (by omega)).mono fun _ _ => trivial

theorem Runs.andB {c : Nat} {d : Bld Nat} (hd : Runs I (fun _ => True) d) : Runs I (fun _ => True) (Plan.andB c d) := by
  unfold Plan.andB; exact Runs.ite1 hd (Runs.lit _)

theorem Runs.cellsBoundB (what : String) (n m : Nat) : Runs I (fun _ => True) (Plan.cellsBoundB what n m) := by
  unfold Plan.cellsBoundB
  exact (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
    (Runs.andB ((Runs.call1 _ (by rfl)).bind fun _ _ => Runs.andB ((Runs.call1 _ (by rfl)).bind fun _ _ =>
      (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
      (Runs.call1 _ (by rfl)).bind fun _ _ => Runs.ite1 (Runs.lit _) (Runs.lit _)))).bind fun _ _ => Runs.guard _ _ _

theorem Runs.packWidthsB (o : Bool) (n lo hi : Nat) : Runs I (fun _ => True) (Plan.packWidthsB o n lo hi) := by
  unfold Plan.packWidthsB
  split
  · exact (Runs.wordsB _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
      (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => Runs.pure trivial
  · exact (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => Runs.pure trivial

theorem Runs.packWideB (k m T : Nat) : Runs I (fun _ => True) (Plan.packWideB k m T) := by
  unfold Plan.packWideB
  split
  · exact Runs.lit _
  · exact (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => Runs.call1 _ (by rfl)

theorem Runs.cellsLayB (n w P : Nat) : Runs I (fun _ => True) (Plan.cellsLayB n w P) := by
  unfold Plan.cellsLayB
  exact (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.scanB _ _ _ _ _).bind fun _ hr =>
    (Runs.nth _ (by omega)).bind fun _ _ => Runs.pure trivial

theorem Runs.catB (n₁ n₂ : Nat) : Runs I (fun _ => True) (Plan.catB n₁ n₂) := by
  unfold Plan.catB
  exact (Runs.call1 _ (by rfl)).bind fun _ _ => Runs.posB.bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
    (Runs.constB _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => Runs.pure trivial

theorem Runs.catColB (t : QAtomicType) (n n₁ n₂ x y : Nat) : Runs I (fun _ => True) (Plan.catColB t n n₁ n₂ x y) := by
  unfold Plan.catColB
  exact (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.ctorB _ _ _).bind fun _ _ => (Runs.srcB _ _).bind fun _ _ =>
    (Runs.srcB _ _).bind fun _ _ => (Runs.listB _).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.callK _ _).bind fun r hr =>
      (Runs.nth _ (by rw [hr]; decide)).mono fun _ _ => trivial

theorem Runs.shiftB (n x s : Nat) : Runs I (fun _ => True) (Plan.shiftB n x s) := by
  unfold Plan.shiftB
  exact (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.ctorB _ _ _).bind fun _ _ => (Runs.srcB _ _).bind fun _ _ =>
    (Runs.srcB _ _).bind fun _ _ => (Runs.listB _).bind fun _ _ => (Runs.listB _).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.u64B _).bind fun _ _ => (Runs.ctorB _ _ _).bind fun _ _ =>
    (Runs.listB _).bind fun _ _ => (Runs.callK _ _).bind fun r hr =>
      (Runs.nth _ (by rw [hr]; decide)).mono fun _ _ => trivial

theorem Runs.whereB (n keep : Nat) : Runs I (fun _ => True) (Plan.whereB n keep) := by
  unfold Plan.whereB
  exact (Runs.lit _).bind fun _ _ => (Runs.constB _ _).bind fun _ _ => (Runs.scanB _ _ _ _ _).bind fun _ hps =>
    (Runs.nth _ (by omega)).bind fun _ _ => (Runs.nth _ (by omega)).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
    (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.ite (k := 1) ((Runs.lit _).bind fun _ _ => Runs.pure rfl)
      ((Runs.projB _ _ _ _).bind fun _ _ => Runs.pure rfl)).bind fun _ hr => (Runs.nth _ (by omega)).bind fun _ _ =>
    (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.scanB _ _ _ _ _).bind fun _ h2 =>
    (Runs.nth _ (by omega)).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ =>
    (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.constB _ _).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.constB _ _).bind fun _ _ => (Runs.scanB _ _ _ _ _).bind fun _ h3 =>
    (Runs.nth _ (by omega)).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => Runs.pure trivial

theorem Runs.keepB (T : TabB) (b : Nat) :
    Runs I (fun U => Cols.shape U.key = Cols.shape T.key ∧ Cols.shape U.val = Cols.shape T.val) (Plan.keepB T b) := by
  unfold Plan.keepB
  refine (Runs.whereB _ _).bind fun q _ => ?_
  obtain ⟨k, sel⟩ := q
  exact (Runs.gatherCols _ _ _ _).bind fun _ hk => (Runs.gatherCols _ _ _ _).bind fun _ hv => Runs.pure ⟨hk, hv⟩

/-- `concatB` of one pair of columns runs when `concatColB` does at every renaming of them. -/
theorem Runs.concatB_single (n n₁ n₂ off : Nat) (x y : Col)
    (hc : ∀ n₁' n₂' x' y', Col.shape x' = Col.shape x → Col.shape y' = Col.shape y →
      Runs I (fun c => Col.shape c = Col.shape x) (Plan.concatColB n n₁' n₂' off x' y')) :
    Runs I (fun r => Cols.shape r = Cols.shape [x]) (Plan.concatB n n₁ n₂ off [x] [y]) := by
  rw [Plan.concatB_single]
  refine (Runs.funC (C := Col.shape x) (fun zs hzs => ?_) fun m zs hzs => ?_).bind fun z hz =>
    Runs.pure (by simp [Cols.shape, hz])
  · rcases zs with _ | ⟨⟨n₁', x'⟩, _ | ⟨⟨n₂', y'⟩, _ | ⟨_, _⟩⟩⟩ <;> simp [Cols.shape] at hzs
    obtain ⟨h1, h2⟩ := hzs
    unfold concatBody
    dsimp only
    rw [dif_pos (Nat.le_of_eq (Col.size_of_shape h1))]
    exact (hc n₁' n₂' x' y' h1 h2).bind fun c h => Runs.pure h
  · rcases zs with _ | ⟨⟨n₁', x'⟩, _ | ⟨⟨n₂', y'⟩, _ | ⟨_, _⟩⟩⟩
    · unfold concatBody; exact Typed.throw _
    · unfold concatBody; exact Typed.throw _
    · have g1 := hzs (n₁', x') (by simp)
      have g2 := hzs (n₂', y') (by simp)
      unfold concatBody
      refine Typed.dite (fun _ => ?_) fun _ => Typed.throw _
      exact (Typed.concatColB_of (S := [n]) (k := x'.size) (fun _ _ _ _ _ _ h' => Typed.concatBOf _ _ _ _ _ _ _ h')
        n n₁' n₂' off x' y' (Nat.le_refl _) (.inr (List.mem_singleton_self n)) g1.1 g2.1 g1.2 g2.2).bind fun _ _ =>
        Typed.pure trivial
    · unfold concatBody; exact Typed.throw _

/-- **`concatB` runs** on two sides of one object `A`, answering the first's shape: induction on `A`, as `ColsOf`. -/
theorem Runs.concatB_atom (n n₁ n₂ off : Nat) (p q : String) (t u : QAtomicType) (e e' : Nat) :
    Runs I (fun r => Cols.shape r = Cols.shape [Col.atom p t e]) (Plan.concatB n n₁ n₂ off [.atom p t e] [.atom q u e']) :=
  Runs.concatB_single _ _ _ _ _ _ fun _ _ x' y' hx hy => by
    cases x' <;> simp only [Col.shape, reduceCtorEq, Col.atom.injEq, and_true] at hx
    cases y' <;> simp only [Col.shape, reduceCtorEq, Col.atom.injEq, and_true] at hy
    obtain ⟨rfl, rfl⟩ := hx
    simp only [Plan.concatColB]
    exact (Runs.catColB _ _ _ _ _ _).bind fun _ _ => Runs.pure rfl

theorem Runs.concatB_arr {b : Obj} {f g : Cols} (hf : ColsOf b f) (hg : ColsOf b g)
    (ih : ∀ {xs ys : Cols}, ColsOf b xs → ColsOf b ys → ∀ n n₁ n₂ off,
      Runs I (fun r => Cols.shape r = Cols.shape xs) (Plan.concatB n n₁ n₂ off xs ys))
    (n n₁ n₂ off : Nat) (p q : String) (m lo hi m' lo' hi' : Nat) :
    Runs I (fun r => Cols.shape r = Cols.shape [Col.arr p m lo hi f])
      (Plan.concatB n n₁ n₂ off [.arr p m lo hi f] [.arr q m' lo' hi' g]) :=
  Runs.concatB_single _ _ _ _ _ _ fun _ _ x' y' hx hy => by
    cases x' <;> simp only [Col.shape, reduceCtorEq, Col.arr.injEq, true_and] at hx
    cases y' <;> simp only [Col.shape, reduceCtorEq, Col.arr.injEq, true_and] at hy
    obtain ⟨rfl, hf1⟩ := hx
    simp only [Plan.concatColB]
    refine (Runs.catB _ _).bind fun r _ => ?_
    obtain ⟨m'', o⟩ := r
    dsimp only
    exact (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.guard _ _ _).bind fun _ _ =>
      ((Runs.shiftB _ _ _).bind fun _ _ => Runs.catColB _ _ _ _ _ _).bind fun _ _ =>
      ((Runs.shiftB _ _ _).bind fun _ _ => Runs.catColB _ _ _ _ _ _).bind fun _ _ =>
      (ih (ColsOf.shape b hf hf1) (ColsOf.shape b hg hy.2) _ _ _ _).bind fun _ hf' =>
        Runs.pure (by simp only [Col.shape, hf', hf1])

theorem Runs.concatB_sum {a b : Obj} {x y x2 y2 : Cols} (ha : ColsOf a x) (hb : ColsOf b y) (ka : ColsOf a x2)
    (kb : ColsOf b y2)
    (iha : ∀ {xs ys : Cols}, ColsOf a xs → ColsOf a ys → ∀ n n₁ n₂ off,
      Runs I (fun r => Cols.shape r = Cols.shape xs) (Plan.concatB n n₁ n₂ off xs ys))
    (ihb : ∀ {xs ys : Cols}, ColsOf b xs → ColsOf b ys → ∀ n n₁ n₂ off,
      Runs I (fun r => Cols.shape r = Cols.shape xs) (Plan.concatB n n₁ n₂ off xs ys))
    (n n₁ n₂ off : Nat) (p q : String) (tag tag' : Nat) :
    Runs I (fun r => Cols.shape r = Cols.shape [Col.sum p tag x y])
      (Plan.concatB n n₁ n₂ off [.sum p tag x y] [.sum q tag' x2 y2]) :=
  Runs.concatB_single _ _ _ _ _ _ fun _ _ x' y' hx hy => by
    cases x' <;> simp only [Col.shape, reduceCtorEq, Col.sum.injEq, true_and] at hx
    cases y' <;> simp only [Col.shape, reduceCtorEq, Col.sum.injEq, true_and] at hy
    obtain ⟨rfl, hx1, hx2⟩ := hx
    simp only [Plan.concatColB]
    exact (Runs.catColB _ _ _ _ _ _).bind fun _ _ =>
      (iha (ColsOf.shape a ha hx1) (ColsOf.shape a ka hy.2.1) _ _ _ _).bind fun _ e1 =>
      (ihb (ColsOf.shape b hb hx2) (ColsOf.shape b kb hy.2.2) _ _ _ _).bind fun _ e2 =>
      Runs.pure (by simp only [Col.shape, e1, e2, hx1, hx2])

/-- **`concatB` runs** on two sides of one object `A`, answering the first's shape: induction on `A`, as `ColsOf`. -/
theorem Runs.concatB : ∀ (A : Obj) {xs ys : Cols}, ColsOf A xs → ColsOf A ys → ∀ n n₁ n₂ off,
    Runs I (fun r => Cols.shape r = Cols.shape xs) (Plan.concatB n n₁ n₂ off xs ys)
  | .atom t, _, _, ⟨p, e, rfl⟩, ⟨q, e', rfl⟩, n, n₁, n₂, off => Runs.concatB_atom n n₁ n₂ off p q t t e e'
  | .arr b, _, _, ⟨p, m, lo, hi, f, rfl, hf⟩, ⟨q, m', lo', hi', g, rfl, hg⟩, n, n₁, n₂, off
  | .set b, _, _, ⟨p, m, lo, hi, f, rfl, hf⟩, ⟨q, m', lo', hi', g, rfl, hg⟩, n, n₁, n₂, off
  | .nonEmpty b, _, _, ⟨p, m, lo, hi, f, rfl, hf⟩, ⟨q, m', lo', hi', g, rfl, hg⟩, n, n₁, n₂, off =>
    Runs.concatB_arr hf hg (fun h k => Runs.concatB b h k) n n₁ n₂ off p q m lo hi m' lo' hi'
  | .prod a b, _, _, ⟨c1, c2, rfl, h1, h2⟩, ⟨d1, d2, rfl, k1, k2⟩, n, n₁, n₂, off => by
    rw [concatB_append _ _ _ _ (by rw [ColsOf.length_eq h1, ColsOf.length_eq k1])]
    exact (Runs.concatB a h1 k1 n n₁ n₂ off).bind fun _ e1 => (Runs.concatB b h2 k2 n n₁ n₂ off).bind fun _ e2 =>
      Runs.pure (by simp only [Cols.shape_eq_map, List.map_append] at e1 e2 ⊢; rw [e1, e2])
  | .sum a b, _, _, h, k, n, n₁, n₂, off => by
    simp only [ColsOf] at h k
    cases hb : Obj.band a b with
    | some t =>
      simp only [hb] at h k
      obtain ⟨p, e, rfl⟩ := h
      obtain ⟨q, e', rfl⟩ := k
      exact Runs.concatB_atom n n₁ n₂ off p q t t e e'
    | none =>
      simp only [hb] at h k
      obtain ⟨p, tag, x, y, rfl, ha, hb'⟩ := h
      obtain ⟨q, tag', x2, y2, rfl, ka, kb⟩ := k
      exact Runs.concatB_sum ha hb' ka kb (fun h k => Runs.concatB a h k) (fun h k => Runs.concatB b h k)
        n n₁ n₂ off p q tag tag'
  | .one, _, _, rfl, rfl, n, n₁, n₂, off => by
    unfold Plan.concatB
    exact Runs.pure rfl
  | .fix _, _, _, h, _, _, _, _, _ => by simp only [ColsOf] at h

theorem Runs.unionB {A C : Obj} {R S : TabB} (hRk : ColsOf A R.key) (hRv : ColsOf C R.val) (hSk : ColsOf A S.key)
    (hSv : ColsOf C S.val) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape R.val) (Plan.unionB R S) := by
  unfold Plan.unionB
  refine (Runs.funT (Q := fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape R.val)
    (fun Us hsh => ?_) fun m Us hU => ?_).mono fun V ⟨U, hU, h1, h2⟩ => ⟨h1.trans hU.1, h2.trans hU.2⟩
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hsh
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hsh
    try dsimp only
    refine (Runs.catB _ _).bind fun q _ => ?_
    obtain ⟨n, off⟩ := q
    dsimp only
    exact (Runs.concatB A (ColsOf.shape A hRk a1) (ColsOf.shape A hSk a3) _ _ _ _).bind fun _ hk =>
      (Runs.concatB C (ColsOf.shape C hRv a2) (ColsOf.shape C hSv a4) _ _ _ _).bind fun _ hv =>
      (Runs.canonT _).mono fun U hU => ⟨hU.1.trans (hk.trans a1), hU.2.trans (hv.trans a2)⟩
  · refine (?_ : Typed m (fun U => AllGe m U.regs) _).mono fun _ _ => trivial
    rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Typed.throw _
    have hm1 : AllGe m R1.regs := fun a ha => hU a (by simp [ha])
    have hm2 : AllGe m S1.regs := fun a ha => hU a (by simp [ha])
    have hnR : m ≤ R1.n := hm1 _ (by rw [TabB.regs_eq]; simp)
    have hnS : m ≤ S1.n := hm2 _ (by rw [TabB.regs_eq]; simp)
    have hkR : AllGe m (Cols.regs R1.key) := fun a ha => hm1 a (by rw [TabB.regs_eq]; simp [ha])
    have hvR : AllGe m (Cols.regs R1.val) := fun a ha => hm1 a (by rw [TabB.regs_eq]; simp [ha])
    have hkS : AllGe m (Cols.regs S1.key) := fun a ha => hm2 a (by rw [TabB.regs_eq]; simp [ha])
    have hvS : AllGe m (Cols.regs S1.val) := fun a ha => hm2 a (by rw [TabB.regs_eq]; simp [ha])
    refine (Typed.catB hnR hnS).bind fun ⟨n, off⟩ hno => ?_
    refine (Typed.concatBOf (S := []) (Col.sizes R1.key + 1) n R1.n S1.n off R1.key S1.key (Nat.lt_succ_self _)
      (.inl hno.1) hnR hnS hkR hkS).bind fun ck' hck' => ?_
    refine (Typed.concatBOf (S := []) (Col.sizes R1.val + 1) n R1.n S1.n off R1.val S1.val (Nat.lt_succ_self _)
      (.inl hno.1) hnR hnS hvR hvS).bind fun cv' hcv' => ?_
    refine Typed.canonT _ ?_
    intro a ha
    simp only [TabB.regs, Cols.regs_append, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · exact hno.1
    · simpa using hck' a ha
    · simpa using hcv' a ha

/-- `packB` answers columns of the shape of `cs`, from no premise: induction on `Col.sizes`, as `Typed.packB`. -/
theorem Runs.packB (k : Nat) : ∀ (o : Bool) (n : Nat) (cs : Cols),
    Runs I (fun r => Cols.shape r = Cols.shape cs) (Plan.packB o k n cs) := by
  intro o n cs
  induction hs : Col.sizes cs using Nat.strongRecOn generalizing o n cs with
  | _ s ih =>
    unfold Plan.packB
    refine (Runs.mapM (g := Col.shape) (h := fun c => Col.shape c.1) fun x _ => ?_).mono fun bs h => ?_
    · obtain ⟨c, hc⟩ := x
      have hle := Col.size_le_of_mem hc
      rcases c with ⟨p, t, e⟩ | ⟨p, mm, lo, hi, f⟩ | ⟨p, tag, x, y⟩
      · exact Runs.pure rfl
      · have hf : Col.sizes f < s := by simp [Col.size] at hle; omega
        obtain ⟨L, Y, h1, -, -, h4⟩ := regsOf_spec [Col.arr p mm lo hi f]
        rw [regsOf_eq] at h1
        obtain rfl := pure_inj h1
        have hrec : ∀ (n' l h : Nat) (g : Cols), Col.sizes g < s → Cols.shape g = Cols.shape f →
            Runs I (fun r : Array Nat => r.size = (Cols.regs [Col.arr p mm lo hi f]).length)
              (Plan.packB false k n' g >>= fun f' => regsOf [Col.arr p n' l h f'] >>= fun L =>
                (Pure.pure L.toArray : Bld (Array Nat))) :=
          fun n' l h g hg hgs => (ih _ hg false n' g rfl).bind fun f' hf' => by
            rw [regsOf_eq, pure_bind]
            refine Runs.pure ?_
            have e := Cols.regs_shape f'
            rw [hf', hgs, Cols.regs_shape] at e
            simp [Cols.regs, Col.regs, e]
        refine (Runs.cellsBoundB _ _ _).bind fun _ _ => (Runs.packWidthsB _ _ _ _).bind fun q _ => ?_
        obtain ⟨sw, w⟩ := q
        refine (Runs.prefixB _ _ _).bind fun q _ => ?_
        obtain ⟨P, T⟩ := q
        dsimp only
        refine (Runs.packWideB _ _ _).bind fun wide _ => (Runs.lit _).bind fun _ _ =>
          (Runs.call1 _ (by rfl)).bind fun _ _ =>
          (Runs.ite (hrec _ _ _ _ hf rfl) (Runs.ite (hrec _ _ _ _ hf rfl) ?_)).bind fun rs hrs => ?_
        · refine (Runs.expandB _ _).bind fun q _ => ?_
          obtain ⟨T', G, u⟩ := q
          refine (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
            (Runs.gatherCols _ _ _ _).bind fun g hg => (Runs.cellsLayB _ _ _).bind fun q _ => ?_
          obtain ⟨lo', hi'⟩ := q
          dsimp only
          have hgs : Col.sizes g ≤ Col.sizes f := by rw [← Col.sizes_shape g, hg, Col.sizes_shape]; exact Nat.le_refl _
          split
          · refine (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
              (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
              (Runs.pure (Q := fun _ : Nat × Nat => True) trivial).bind fun _ _ => ?_
            exact hrec _ _ _ _ (Nat.lt_of_le_of_lt hgs hf) hg
          · refine (Runs.pure (Q := fun _ : Nat × Nat => True) trivial).bind fun _ _ => ?_
            exact hrec _ _ _ _ (Nat.lt_of_le_of_lt hgs hf) hg
        · obtain ⟨cs', hw, -, -, hsh⟩ := h4 rs.toList [] (by simp [hrs])
          rw [List.append_nil] at hw
          rw [hw, pure_bind]
          obtain ⟨c', rfl, hc'⟩ := Cols.shape_singleton hsh
          exact Runs.pure hc'
      · have hx : Col.sizes x < s := by simp [Col.size] at hle; omega
        have hy : Col.sizes y < s := by simp [Col.size] at hle; omega
        exact (ih _ hx true n x rfl).bind fun x' hx' => (ih _ hy true n y rfl).bind fun y' hy' =>
          Runs.pure (by simp only [Col.shape, hx', hy'])
    · rw [Cols.shape_eq_map, Cols.shape_eq_map, h]
      simp

theorem Runs.packT (T : TabB) (k : Nat) :
    Runs I (fun U => Cols.shape U.key = Cols.shape T.key ∧ Cols.shape U.val = Cols.shape T.val) (Plan.packT T k) := by
  unfold Plan.packT
  refine (Runs.funT (Q := fun U => Cols.shape U.key = Cols.shape T.key ∧ Cols.shape U.val = Cols.shape T.val)
    (fun Us hsh => ?_) fun m Us hU => ?_).mono fun V ⟨U, hU, h1, h2⟩ => ⟨h1.trans hU.1, h2.trans hU.2⟩
  · rcases Us with _ | ⟨T1, _ | ⟨T2, Us⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hsh
    obtain ⟨h1, h2⟩ := hsh
    try dsimp only
    exact (Runs.packB k false _ _).bind fun _ hk => (Runs.packB k false _ _).bind fun _ hv =>
      Runs.pure ⟨hk.trans h1, hv.trans h2⟩
  · rcases Us with _ | ⟨T1, _ | ⟨T2, Us⟩⟩ <;> try exact Typed.throw _
    have hm : AllGe m T1.regs := fun a ha => hU a (by simp [ha])
    have hn : m ≤ T1.n := hm _ (by rw [TabB.regs_eq]; simp)
    have hk : AllGe m (Cols.regs T1.key) := fun a ha => hm a (by rw [TabB.regs_eq]; simp [ha])
    have hv : AllGe m (Cols.regs T1.val) := fun a ha => hm a (by rw [TabB.regs_eq]; simp [ha])
    exact (Typed.packB k false _ _ hn hk).bind fun _ _ => (Typed.packB k false _ _ hn hv).bind fun _ _ =>
      Typed.pure trivial

/-- A builder that `Runs` and `Grows` runs from any register count and `Ordered` functions, only extending them: what
    `Builds.ite_true` / `Builds.ite_false` ask of the branch not taken. -/
theorem Runs.runG {b : Bld (Array Nat)} {Q : Array Nat → Prop} (hr : Runs I Q b) (hg : Grows I b) (n0 : Nat)
    (fg0 : Array Fun × Array Fun) (ho : Ordered fg0.1) :
    ∃ r j n' fg', b.run (#[], n0, fg0.1, fg0.2, fun _ => Pure.pure none) =
      .ok (r, j, n', fg'.1, fg'.2, fun _ => Pure.pure none) ∧
      Q r ∧ Ordered fg'.1 ∧ (∃ a, fg'.1 = fg0.1 ++ a) ∧ GExt I fg0 fg' := by
  obtain ⟨x, ⟨j, n', fs', gs', pre'⟩, e, -, hp, q⟩ := hr (#[], n0, fg0.1, fg0.2, fun _ => Pure.pure none)
  obtain ⟨o', -, ext, gx, -⟩ := hg _ _ _ e ho (by simp [Instr.callsB])
  simp only at hp; subst hp
  exact ⟨x, j, n', (fs', gs'), e, q, o', ext, gx⟩

/-- **`ite c t (ite d t e)` builds** the branch its bits `bc`, `bd` pick: `t` (`keep`) where either is set, else `e`
    (`cut`); the branches not taken only run (`Runs`, `Grows`), so their premises are asked only where taken. -/
theorem Builds.ite2R {fg : Array Fun × Array Fun} {c d L : Nat} {bc bd : Bool} {t e : Bld (Array Nat)}
    {k : Array Nat → Bld (Array Nat)} {rs ot oe out : Array Val}
    (hc : rs[c]? = some (.bit bc)) (hd : rs[d]? = some (.bit bd)) (hst : ot.size = L) (hse : oe.size = L)
    (hfo : Ordered fg.1) (hrt : Runs I (fun r => r.size = L) t) (hgt : Grows I t) (hre : Runs I (fun r => r.size = L) e)
    (hge : Grows I e)
    (ht : (bc = true ∨ bd = true) → ∀ fg0 : Array Fun × Array Fun, (∃ x, fg0.1 = fg.1 ++ x) → GExt I fg fg0 →
      Ordered fg0.1 → ∃ fg1, Builds abiOf I fg0 fg1 t rs ot ∧ Ordered fg1.1)
    (he : bc = false → bd = false → ∀ fg0 : Array Fun × Array Fun, (∃ x, fg0.1 = fg.1 ++ x) → GExt I fg fg0 →
      Ordered fg0.1 → ∃ fg1, Builds abiOf I fg0 fg1 e rs oe)
    (hk : ∀ (fg1 : Array Fun × Array Fun) (a : Array Nat) (R : Array Val), (∃ x, fg1.1 = fg.1 ++ x) →
      GExt I fg fg1 → Ordered fg1.1 →
      a.toList.mapM (fun x => R[x]?) = some (if bc then ot else if bd then ot else oe).toList →
      Extends rs R → ∃ fg', Builds abiOf I fg1 fg' (k a) R out) :
    ∃ fg', Builds abiOf I fg fg' (Plan.ite c t (Plan.ite d t e) >>= k) rs out := by
  have hB : ∃ fg2 : Array Fun × Array Fun, (∃ x, fg2.1 = fg.1 ++ x) ∧ GExt I fg fg2 ∧
      Builds abiOf I fg fg2 (Plan.ite c t (Plan.ite d t e)) rs (if bc then ot else if bd then ot else oe) := by
    cases bc
    · obtain ⟨r1, j1, n1, f1, e1, s1, o1, x1, g1⟩ := hrt.runG hgt rs.size fg hfo
      cases bd
      · obtain ⟨r2, j2, n2, f2, e2, s2, o2, x2, g2⟩ := hrt.runG hgt rs.size f1 o1
        obtain ⟨f3, h3⟩ := he rfl rfl f2 (exFun_trans x1 x2) (g1.trans g2) o2
        have h3' := h3; obtain ⟨x3, g3, -⟩ := h3'
        exact ⟨f3, exFun_trans (exFun_trans x1 x2) x3, (g1.trans g2).trans g3, Builds.ite_false hc e1
          (Builds.ite_false hd e2 h3 (by simp [s2, hse]) ⟨x2, g2⟩) (by simp [s1, hse]) ⟨x1, g1⟩⟩
      · obtain ⟨f2, h2, o2⟩ := ht (.inr rfl) f1 x1 g1 o1
        have h2' := h2; obtain ⟨x2, g2, -⟩ := h2'
        obtain ⟨r3, j3, n3, f3, e3, s3, -, x3, g3⟩ := hre.runG hge rs.size f2 o2
        exact ⟨f3, exFun_trans (exFun_trans x1 x2) x3, (g1.trans g2).trans g3, Builds.ite_false hc e1
          (Builds.ite_true hd h2 e3 (by simp [s3, hst]) ⟨x3, g3⟩) (by simp [s1, hst]) ⟨x1, g1⟩⟩
    · obtain ⟨f1, h1, o1⟩ := ht (.inl rfl) fg ⟨#[], by simp⟩ (GExt.refl _) hfo
      have h1' := h1; obtain ⟨x1, g1, -⟩ := h1'
      obtain ⟨r2, j2, n2, f2, e2, s2, -, x2, g2⟩ := (Runs.ite (c := d) hrt hre).runG (Grows.ite hgt hge) rs.size f1 o1
      exact ⟨f2, exFun_trans x1 x2, g1.trans g2, Builds.ite_true hc h1 e2 (by simp [s2, hst]) ⟨x2, g2⟩⟩
  obtain ⟨fg2, x2, g2, h2⟩ := hB
  exact Builds.bindFG (Free.ite _ _ _) h2 fun a R h hE =>
    hk fg2 a R x2 g2 (Builds.ordered h2 (Grows.ite hgt (Grows.ite hgt hge)) hfo) h hE

/-- **`packB` of one array column over atom columns builds**, branch by branch: the widths `w` (`hwb`, from the starts
    `s`: at `o` a null bound read as `0`, `max` with the zeros `z`, else `[lo, hi)` as is), `prefixB`, the bits
    `m = 0` and `m / k < T` (`k = 0` the literal `false`), `Builds.ite2R` over `ite (m = 0) keep (ite wide keep cut)`.
    `keep` is the recursion `hrecK`, asked only where a bit is set; `cut` is `packCutB_builds`, whose kernel answers
    `hcut` and recursion `hrecC` are asked only where both are clear, as `ValsB.pack` computes them only there. Then
    `withRegs` hands the one column `c` back to `kk`, which reads, per branch, `m`, `lo`, `hi` and `xk`'s registers or
    the count `Tv`, the new bounds `loc`, `hic`, and `yk`'s registers. -/
theorem packLeafB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {o : Bool} {k n m lo hi : Nat} {p : String}
    {f : Cols} {A : Obj} {ox : Bool} {nv mv Tv : USize} {x xk : ValsB ox A mv} {ye : List Val}
    {lc hcl z sc ec z0 wc oc z1 scx G0 g1 uc gs ac hic0 bc loc hic : Enc} {f4 f6 f7 f8 f9 : Option UInt64}
    {r0 r1 : Enc × Option UInt64} {kk : Cols → Bld (Array Nat)} {out : Array Val}
    (hA : ColsOf A f)
    (hn : rs[n]? = some (.size nv)) (hm : rs[m]? = some (.size mv)) (hlo : rs[lo]? = some (Reg.put lc))
    (hhi : rs[hi]? = some (Reg.put hcl)) (hx : (Cols.regs f).mapM (fun i => rs[i]?) = some x.regVals)
    (h1 : nv < 2 ^ 63) (h2 : mv < 2 ^ 63) (h3 : ¬ 2 ^ 63 / (mv + 1) < nv + 1)
    (hz : o = true → kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) nv 0 = .ok z)
    (hsm : o = true → ∃ f, kscan .max false .i64 .i64 nv none [(nv, lc), (nv, z)] [] [] = .ok (sc, f))
    (hem : o = true → ∃ f, kscan .max false .i64 .i64 nv none [(nv, hcl), (nv, z)] [] [] = .ok (ec, f))
    (hsc0 : o = false → sc = lc) (hec0 : o = false → ec = hcl)
    (hwb : kscan .sub false .i64 .i64 nv none [(nv, ec), (nv, sc)] [] [] = .ok (wc, f4))
    (hz0 : colConst nv 0 = .ok z0)
    (hk0 : kscan .add false .i64 .i64 nv (some z0) [(nv, z0), (nv, wc)] [] [] = .ok r0) (hr0 : nv ≠ 0 → r0.2.isSome)
    (hT : Tv = if nv = 0 then 0 else (r0.2.getD 0).toUSize + 0)
    (hye : (Cols.regs f).length = ye.length)
    (hcut : mv ≠ 0 → ¬ (k ≠ 0 ∧ mv / k.toUSize < Tv) → ∃ y : ValsB ox A Tv,
      kscan .sub false .i64 .i64 nv none [(nv, r0.1), (nv, wc)] [] [] = .ok (oc, f7) ∧
      kscatter .max nv oc .pos (Tv + 1) 0 = .ok scx ∧ colConst (Tv + 1) 0 = .ok z1 ∧
      kscan .max false .i64 .i64 (Tv + 1) (some z1) [(Tv + 1, z1), (Tv + 1, scx)] [] [] = .ok r1 ∧
      (Tv + 1 ≠ 0 → r1.2.isSome) ∧ kgather Tv .pos (Tv + 1) r1.1 = .ok G0 ∧ kgather Tv G0 nv oc = .ok g1 ∧
      kscan .sub false .i64 .i64 Tv none [(Tv, .pos), (Tv, g1)] [] [] = .ok (uc, f8) ∧
      kgather Tv G0 nv sc = .ok gs ∧
      kscan .add false .i64 .i64 Tv none [(Tv, gs), (Tv, uc)] [] [] = .ok (ac, f9) ∧
      ValsB.gather Tv ac x = .ok y ∧ kscan .first false .i64 .i64 nv none [(nv, r0.1)] [] [] = .ok (hic0, f6) ∧
      (o = true → ∃ f, kscan .max false .i64 .i64 nv none [(nv, lc), (nv, lc)] [] [(.and, 0), (.or, 0x7fffffffffffffff)] =
        .ok (bc, f)) ∧
      (o = true → ∃ f, kscan .min false .i64 .i64 nv none [(nv, bc), (nv, oc)] [] [] = .ok (loc, f)) ∧
      (o = true → ∃ f, kscan .min false .i64 .i64 nv none [(nv, bc), (nv, hic0)] [] [] = .ok (hic, f)))
    (hloc0 : o = false → loc = oc) (hhic0 : o = false → hic = hic0) (hfo : Ordered fg.1)
    (hrecK : (mv = 0 ∨ (k ≠ 0 ∧ mv / k.toUSize < Tv)) → ∀ (fg2 : Array Fun × Array Fun) (R : Array Val),
      (∃ a, fg2.1 = fg.1 ++ a) → GExt I fg fg2 →
      Ordered fg2.1 → Extends rs R → R[m]? = some (.size mv) → R[lo]? = some (Reg.put lc) →
      R[hi]? = some (Reg.put hcl) → (Cols.regs f).mapM (fun i => R[i]?) = some x.regVals →
      ∃ fg', Builds abiOf I fg2 fg' (do
        let f' ← packB false k m f
        let L ← regsOf [.arr p m lo hi f']
        Pure.pure L.toArray) R ([.size mv, Reg.put lc, Reg.put hcl] ++ xk.regVals).toArray ∧ Ordered fg'.1)
    (hrecC : mv ≠ 0 → ¬ (k ≠ 0 ∧ mv / k.toUSize < Tv) → ∀ y : ValsB ox A Tv, ValsB.gather Tv ac x = .ok y →
      ∀ (fg2 : Array Fun × Array Fun) (R : Array Val)
      (T' l2 h2 : Nat) (g' : Cols), (∃ a, fg2.1 = fg.1 ++ a) →
      GExt I fg fg2 → Ordered fg2.1 → Extends rs R → R[T']? = some (.size Tv) → R[l2]? = some (Reg.put loc) →
      R[h2]? = some (Reg.put hic) → Cols.shape g' = Cols.shape f →
      (Cols.regs g').mapM (fun i => R[i]?) = some y.regVals →
      ∃ fg', Builds abiOf I fg2 fg' (do
        let f' ← packB false k T' g'
        let L ← regsOf [.arr p T' l2 h2 f']
        Pure.pure L.toArray) R ([.size Tv, Reg.put loc, Reg.put hic] ++ ye).toArray)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (R : Array Val) (c : Col), (∃ a, fg2.1 = fg.1 ++ a) → GExt I fg fg2 →
      Ordered fg2.1 → Extends rs R → ColsOf (.arr A) [c] → Cols.shape [c] = Cols.shape [Col.arr p m lo hi f] →
      (Cols.regs [c]).mapM (fun i => R[i]?) = some (if decide (mv = 0) then [.size mv, Reg.put lc, Reg.put hcl] ++ xk.regVals
        else if decide (k ≠ 0 ∧ mv / k.toUSize < Tv) then [.size mv, Reg.put lc, Reg.put hcl] ++ xk.regVals
        else [.size Tv, Reg.put loc, Reg.put hic] ++ ye) →
      ∃ fg', Builds abiOf I fg2 fg' (kk [c]) R out) :
    ∃ fg', Builds abiOf I fg fg' (packB o k n [.arr p m lo hi f] >>= kk) rs out := by
  unfold packB
  simp (config := { etaStruct := .none }) only [List.attach_cons, List.attach_nil, List.map_nil, List.mapM_cons,
    List.mapM_nil, bind_assoc, pure_bind]
  have key : ∀ X : Unit → Bld (Array Nat), (cellsBoundB "pack" n m >>= X) =
      ((cellsBoundB "pack" n m >>= fun _ => Pure.pure (#[] : Array Nat)) >>= fun _ => X ()) := fun X => by simp
  rw [key]
  refine Builds.bindF (Free.bind (Free.cellsBoundB _ _ _) fun _ => Free.pure _)
    (cellsBoundB_builds (out := (#[] : Array Val)) hn hm h1 h2 h3 fun R _ => Builds.pure fun who => by simp; rfl)
    fun r xs hr => ?_
  have hE0 : Extends rs (rs ++ xs) := fun h => get_app h
  have hx0 := mapM_extends hE0 hx
  up hE0 [hn hm hlo hhi]
  refine Builds.bind2F (Free.packWidthsB _ _ _ _) (packWidthsB_builds hn hlo hhi hz hsm hem hsc0 hec0 hwb)
    fun s w R hsR hwR hE => ?_
  up hE [hn hm hlo hhi]
  replace hx0 := mapM_extends hE hx0
  dsimp only
  simp (config := { etaStruct := .none }) only [bind_assoc]
  refine prefixB_builds (nv := nv) (av := wc) (z := z0) (r := r0) (by rop) hn hwR hz0 hk0 hr0 hfo ?_
  intro fg3 P Tr ys' he3 hf3 hfo3 hP hTr
  rw [← hT] at hTr
  have hE1 : Extends R (R ++ ys') := fun h => get_app h
  up hE1 [hn hm hlo hhi hsR hwR]
  replace hx0 := mapM_extends hE1 hx0
  refine Builds.bind1F (Free.packWideB _ _ _) (packWideB_builds hm hTr) fun xw R1 hxw hE2 => ?_
  up hE2 [hn hm hlo hhi hsR hwR hP hTr]
  replace hx0 := mapM_extends hE2 hx0
  rw [← bind_assoc (lit (.size 0)) (fun c => call1 (kernel% USize.decEq) #[m, c])]
  refine Builds.bind1F (decEq0B_free _) (decEq0B_builds hm) fun xz R2 hxz hE3 => ?_
  up hE3 [hn hm hlo hhi hsR hwR hP hTr hxw]
  replace hx0 := mapM_extends hE3 hx0
  have hlen := hA.regs_length xk
  have hlen' := hye
  have hER2 : Extends rs R2 := fun h => hE3 (hE2 (hE1 (hE (hE0 h))))
  have hrR : ∀ (n' l h : Nat) (g : Cols), Cols.shape g = Cols.shape f →
      Runs I (fun r : Array Nat => r.size = (Cols.regs [Col.arr p m lo hi f]).length)
        (Plan.packB false k n' g >>= fun f' => regsOf [Col.arr p n' l h f'] >>= fun L =>
          (Pure.pure L.toArray : Bld (Array Nat))) :=
    fun n' l h g hgs => (Runs.packB k false n' g).bind fun f' hf' => by
      rw [regsOf_eq, pure_bind]
      refine Runs.pure ?_
      have e := Cols.regs_shape f'
      rw [hf', hgs, Cols.regs_shape] at e
      simp [Cols.regs, Col.regs, e]
  refine Builds.ite2R (L := (Cols.regs [Col.arr p m lo hi f]).length)
    (ot := ([.size mv, Reg.put lc, Reg.put hcl] ++ xk.regVals).toArray)
    (oe := ([.size Tv, Reg.put loc, Reg.put hic] ++ ye).toArray) hxz hxw
    (by simp [Cols.regs, Col.regs, ← hlen]) (by simp [Cols.regs, Col.regs, ← hlen']) hfo3 (hrR _ _ _ _ rfl)
    ((Grows.packB k false m f).bind fun _ => (Grows.of_pure (regsOf_eq _)).bind fun _ => Grows.pure _) ?rc ?gc
    (fun hb fg0 h0 g0 o0 => hrecK (by simpa using hb) fg0 R2 (exFun_trans he3 h0) (hf3.trans g0) o0 hER2 hm hlo hhi
      hx0)
    (fun hb hd fg0 h0 g0 o0 => by
      have hb' : mv ≠ 0 := by simpa using hb
      have hd' : ¬ (k ≠ 0 ∧ mv / k.toUSize < Tv) := by simpa using hd
      obtain ⟨y, ho, hsc, hz1, hk1, hr1, hG, hg1, hu, hgs, hac, hgy, hhi0, hbig, hloc, hhic⟩ := hcut hb' hd'
      exact packCutB_builds (hi := hi) hA hn hm hlo hsR hwR hP hx0 hz0 hk0 hr0 hT ho hsc hz1 hk1 hr1
        hG hg1 hu hgs hac hgy hhi0 hbig hloc hhic hloc0 hhic0 o0 fun fg2' R' T' l2 h2' g' he hf hfo' hE' hT' hl2 hh2
        hsh hreg => hrecC hb' hd' y hgy fg2' R' T' l2 h2' g' (exFun_trans (exFun_trans he3 h0) he) ((hf3.trans g0).trans hf)
        hfo' (fun h => hE' (hER2 h)) hT' hl2 hh2 hsh hreg) ?_
  case rc =>
    refine (Runs.expandB _ _).bind fun q _ => ?_
    obtain ⟨T', G, u⟩ := q
    refine (Runs.gatherB _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
      (Runs.gatherCols _ _ _ _).bind fun g hg => (Runs.cellsLayB _ _ _).bind fun q _ => ?_
    obtain ⟨lo', hi'⟩ := q
    dsimp only
    split
    · refine (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ =>
        (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => ?_
      rw [dif_pos (by rw [← Col.sizes_shape g, hg, Col.sizes_shape]; exact Nat.le_refl _)]
      exact hrR _ _ _ _ hg
    · rw [dif_pos (by rw [← Col.sizes_shape g, hg, Col.sizes_shape]; exact Nat.le_refl _)]
      exact hrR _ _ _ _ hg
  case gc =>
    refine (Grows.expandB _ _).bind fun ⟨T', G, u⟩ => (Grows.gatherB _ _ _ _).bind fun _ =>
      (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.gatherCols _ _ _ _).bind fun g =>
      (Grows.cellsLayB _ _ _).bind fun ⟨lo', hi'⟩ => ?_
    dsimp only
    split
    · refine (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ =>
        (Grows.mapB _ _ _ _ _ _ _ _).bind fun _ => ?_
      split
      · exact (Grows.packB k false _ _).bind fun _ => (Grows.of_pure (regsOf_eq _)).bind fun _ => Grows.pure _
      · exact Grows.throw _
    · split
      · exact (Grows.packB k false _ _).bind fun _ => (Grows.of_pure (regsOf_eq _)).bind fun _ => Grows.pure _
      · exact Grows.throw _
  intro fgc a R3 hext hgext hfoc hread hE4
  have hEa : Extends rs R3 := fun h => hE4 (hER2 h)
  have hl : a.toList.length = (Cols.regs [Col.arr p m lo hi f]).length := by
    rw [omapM_length hread]; split <;> (try split) <;> simp [Cols.regs, Col.regs, ← hlen, ← hlen']
  obtain ⟨cs', hw, hcs', hreg, hlen1⟩ := withRegs_colsOf (.arr A) (cs := [Col.arr p m lo hi f])
    ⟨p, m, lo, hi, f, rfl, hA⟩ a.toList [] (by simpa using hl)
  rw [List.append_nil] at hw
  obtain ⟨c, rfl⟩ : ∃ c, cs' = [c] := by
    cases cs' with
    | nil => simp at hlen1
    | cons c t => cases t <;> simp at hlen1 ⊢
  -- `withRegs` answers one column; `regsOf_spec` says that answer keeps the shape.
  have hsh : Cols.shape [c] = Cols.shape [Col.arr p m lo hi f] := by
    obtain ⟨L, T, hL, -, -, hsp⟩ := regsOf_spec [Col.arr p m lo hi f]
    have hLe := congrArg (fun g => g (#[], 0, #[], #[], fun _ => Pure.pure none)) (hL.symm.trans (regsOf_eq _))
    simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hLe
    obtain ⟨c', hw', -, -, hs'⟩ := hsp a.toList [] (by rw [hLe.1]; simpa using hl)
    rw [List.append_nil, hw] at hw'
    have hc := congrArg (fun g => g (#[], 0, #[], #[], fun _ => Pure.pure none)) hw'
    simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
    rw [hc.1.1]; exact hs'
  simp only [hw, pure_bind]
  refine hkk fgc R3 c (exFun_trans he3 hext) (hf3.trans hgext) hfoc hEa hcs' hsh ?_
  rw [hreg, hread]; congr 1
  split <;> (try split) <;> simp

theorem Runs.groupsW (nr K N : Nat) {ws : List Nat} (hl : ws.length = 2) :
    Runs I (fun r => r.2.length = 3) (Plan.groupsW nr K N ws) := by
  unfold Plan.groupsW
  match ws, hl with
  | [g, p], _ =>
    exact (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.constB _ _).bind fun _ _ =>
      (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.scatterB _ _ _ _ _ _).bind fun _ _ =>
      (Runs.wordsB _ _).bind fun _ _ => (Runs.scatterB _ _ _ _ _ _).bind fun _ _ =>
      (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => (Runs.mapB _ _ _ _ _ _ _ _).bind fun _ _ => Runs.pure rfl

/-- `groupsB` runs on two tables whose middle sides (`R.val`, `S.key`) are sides of one object `B`. -/
theorem Runs.groupsB {B : Obj} {R S : TabB} (hR : ColsOf B R.val) (hS : ColsOf B S.key) :
    Runs I (fun _ => True) (Plan.groupsB R S) := by
  unfold Plan.groupsB
  refine (Runs.catB _ _).bind fun q _ => ?_
  obtain ⟨N, off⟩ := q
  dsimp only
  refine (Runs.concatB B hR hS _ _ _ _).bind fun _ _ => (Runs.ascSeenB _ _).bind fun q _ => ?_
  obtain ⟨K, g, f, p⟩ := q
  dsimp only
  refine (Runs.funW (k := 3) (P := fun _ _ => True) (fun n' es hl => Runs.groupsW _ _ _ (by simpa using hl))
    fun m n' es hn hes => ?_).bind fun q hq => ?_
  · rcases es with _ | ⟨g', _ | ⟨p', _ | ⟨_, _⟩⟩⟩
    · unfold Plan.groupsW; exact Typed.throw _
    · unfold Plan.groupsW; exact Typed.throw _
    · exact Typed.groupsW hn (hes g' (by simp)) (hes p' (by simp))
    · unfold Plan.groupsW; exact Typed.throw _
  · obtain ⟨_, es⟩ := q
    match es, hq with
    | [cR, cS, w], _ => exact Runs.pure trivial
    | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => exact absurd h (by simp)

theorem Runs.compOneB {B : Obj} {R S : TabB} (hR : ColsOf B R.val) (hS : ColsOf B S.key) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val) (Plan.compOneB R S) := by
  unfold Plan.compOneB
  refine (Runs.funT (Q := fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
    (fun Us hsh => ?_) fun m Us hU => ?_).mono fun V ⟨U, hU, h1, h2⟩ => ⟨h1.trans hU.1, h2.trans hU.2⟩
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hsh
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hsh
    try dsimp only
    exact (Runs.groupsB (ColsOf.shape B hR a2) (ColsOf.shape B hS a3)).bind fun x _ =>
      (Runs.compFromB R1 S1 x).mono fun U hU => ⟨hU.1.trans a1, hU.2.trans a4⟩
  · rcases Us with _ | ⟨R1, _ | ⟨S1, _ | ⟨T3, Us⟩⟩⟩ <;> try exact Typed.throw _
    have hm1 : AllGe m R1.regs := fun a ha => hU a (by simp [ha])
    have hm2 : AllGe m S1.regs := fun a ha => hU a (by simp [ha])
    exact (Typed.groupsB hm1 hm2).bind fun x hx => (Typed.compFromB hm1 hm2 hx).mono fun _ _ => trivial

/-- `iteT` runs when the blocks of both its branches do, answering tables of the shapes `ks`, `vs`. -/
theorem Runs.iteT_of_block {c : Nat} {ks vs : Cols} {t e : Bld TabB}
    (ht : Runs I (fun p : List Instr × Array Nat => p.2.size = (Cols.regs (ks ++ vs)).length + 1)
      (Plan.block (Plan.iteFlat c ks vs (Cols.regs (ks ++ vs)).length (Plan.funT [] fun _ => t))))
    (he : Runs I (fun p : List Instr × Array Nat => p.2.size = (Cols.regs (ks ++ vs)).length + 1)
      (Plan.block (Plan.iteFlat c ks vs (Cols.regs (ks ++ vs)).length (Plan.funT [] fun _ => e)))) :
    Runs I (fun U => Cols.shape U.key = Cols.shape ks ∧ Cols.shape U.val = Cols.shape vs) (Plan.iteT c ks vs t e) := by
  unfold Plan.iteT
  rw [regsOf_eq, pure_bind]
  obtain ⟨L, Y, h1, -, -, h4⟩ := regsOf_spec (ks ++ vs)
  rw [regsOf_eq] at h1
  obtain rfl := pure_inj h1
  refine (Runs.ite_of_block ht he).bind fun rs hrs => ?_
  obtain ⟨cs, hw, -, -, hcs⟩ := h4 (rs.toList.drop 1) [] (by simp [hrs])
  rw [List.append_nil] at hw
  rw [hw, pure_bind]
  dsimp only
  refine (Runs.nth _ (by omega)).bind fun n0 _ => Runs.pure ?_
  simp only [Cols.shape_eq_map, List.map_append] at hcs ⊢
  have hl : (ks.map Col.shape).length = ks.length := List.length_map ..
  exact ⟨by rw [List.map_take, hcs, List.take_left' hl], by rw [List.map_drop, hcs, List.drop_left' hl]⟩

/-- `iteT` runs when both branches do, answering tables of the shapes `ks`, `vs`, and are typed above any `m`. -/
theorem Runs.iteT {c : Nat} {ks vs : Cols} {t e : Bld TabB}
    (ht : Runs I (fun T => Cols.shape T.key = Cols.shape ks ∧ Cols.shape T.val = Cols.shape vs) t)
    (he : Runs I (fun T => Cols.shape T.key = Cols.shape ks ∧ Cols.shape T.val = Cols.shape vs) e)
    (htt : ∀ m, Typed m (fun _ => True) t) (het : ∀ m, Typed m (fun _ => True) e) :
    Runs I (fun U => Cols.shape U.key = Cols.shape ks ∧ Cols.shape U.val = Cols.shape vs) (Plan.iteT c ks vs t e) := by
  have hsh : ∀ {V : TabB} {Q : TabB → Prop}, (∃ U, Q U ∧ Cols.shape V.key = Cols.shape U.key ∧
      Cols.shape V.val = Cols.shape U.val) → (∀ U, Q U → Cols.shape U.key = Cols.shape ks ∧
      Cols.shape U.val = Cols.shape vs) → Cols.shape V.key = Cols.shape ks ∧ Cols.shape V.val = Cols.shape vs :=
    fun ⟨U, q, v1, v2⟩ h => ⟨v1.trans (h U q).1, v2.trans (h U q).2⟩
  have hb : ∀ {b : Bld TabB}, Runs I (fun T => Cols.shape T.key = Cols.shape ks ∧ Cols.shape T.val = Cols.shape vs) b →
      (∀ m, Typed m (fun _ => True) b) → Runs I (fun r => r.size = (Cols.regs (ks ++ vs)).length + 1)
        (Plan.iteFlat c ks vs (Cols.regs (ks ++ vs)).length (Plan.funT [] fun _ => b)) :=
    fun hb ht => Runs.iteFlat ((Runs.funT (Ts := []) (fun _ _ => hb) fun m _ _ => ht m).mono
      fun _ h => let ⟨a, b⟩ := hsh h fun _ q => q; IteFits.of_shape a b)
  exact Runs.iteT_of_block (Runs.block (hb ht htt)) (Runs.block (hb he het))

theorem Runs.col1 (p : String) (t : QAtomicType) (e : Nat) : Runs I (fun r => r = e) (Plan.col1 [.atom p t e]) := by
  unfold Plan.col1; exact Runs.pure rfl

/-- Block `j`: `compOneB` of the rows of `R` kept at `j`, from the pseudo-table `C` of one `i64` column. -/
theorem Runs.compBlkB {B : Obj} {C R S : TabB} (hC : ∃ e, C.key = [.atom "" .i64 e]) (hR : ColsOf B R.val)
    (hS : ColsOf B S.key) (j : Nat) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val) (Plan.compBlkB C R S j) := by
  obtain ⟨e, he⟩ := hC
  unfold Plan.compBlkB
  rw [he]
  exact (Runs.col1 _ _ _).bind fun _ _ => (Runs.col1 _ _ _).bind fun _ _ => (Runs.u64B _).bind fun _ _ =>
    (Runs.mapWB _ _ _ _ _).bind fun _ _ => (Runs.keepB _ _).bind fun K hK =>
    (Runs.compOneB (ColsOf.shape B hR hK.2) hS).mono fun U hU => ⟨hU.1.trans hK.1, hU.2⟩

/-- A table of the shapes of `V` has as many registers. -/
theorem TabB.regs_length_of_shape {U V : TabB} (hk : Cols.shape U.key = Cols.shape V.key)
    (hv : Cols.shape U.val = Cols.shape V.val) : U.regs.length = V.regs.length := by
  rw [TabB.regs_eq, TabB.regs_eq, List.length_cons, List.length_cons, List.length_append, List.length_append,
    ← Cols.regs_shape U.key, hk, Cols.regs_shape, ← Cols.regs_shape U.val, hv, Cols.regs_shape]

/-- A round of the block loop runs on an accumulator of `R`'s key and `S`'s value shape, answering as many state
    registers. -/
theorem Runs.compRoundB {A B C : Obj} {A0 Ct R S : TabB} (hRk : ColsOf A R.key) (hRv : ColsOf B R.val)
    (hSk : ColsOf B S.key) (hSv : ColsOf C S.val) (hC : ∃ e, Ct.key = [.atom "" .i64 e])
    (h0k : Cols.shape A0.key = Cols.shape R.key) (h0v : Cols.shape A0.val = Cols.shape S.val) (Cn one n' : Nat) :
    Runs I (fun p => p.1.size = A0.regs.length + 1)
      (Plan.compRoundB A0 Cn one (Plan.compBlkB Ct R S) (List.range' n' (A0.regs.length + 1)).toArray) := by
  obtain ⟨L, Y0, h1, -, -, h4⟩ := tab_spec A0
  rw [tabsRegs_eq] at h1
  obtain rfl : A0.regs = L := by simpa using pure_inj h1
  obtain ⟨V, hV, -, -, hVk, hVv⟩ := h4 (List.range' n' A0.regs.length) [n' + A0.regs.length] (by simp)
  have e : (List.range' n' (A0.regs.length + 1)).toArray.toList =
      List.range' n' A0.regs.length ++ [n' + A0.regs.length] := by
    rw [List.toList_toArray, List.range'_concat, Nat.one_mul]
  unfold Plan.compRoundB
  rw [e, hV]
  simp only [pure_bind, tabsRegs_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine (Runs.call1 _ (by rfl)).bind fun j1 _ => (Runs.packT V _).bind fun P hP =>
    (Runs.compBlkB hC hRv hSk j1).bind fun Bk hB =>
    (Runs.unionB (ColsOf.shape A hRk (hP.1.trans (hVk.trans h0k))) (ColsOf.shape C hSv (hP.2.trans (hVv.trans h0v)))
      (ColsOf.shape A hRk hB.1) (ColsOf.shape C hSv hB.2)).bind fun U hU =>
    (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => Runs.pure ?_
  simp only [Array.size_push, List.size_toArray]
  rw [TabB.regs_length_of_shape (hU.1.trans (hP.1.trans hVk)) (hU.2.trans (hP.2.trans hVv))]

/-- `compLoopBody` runs on the block `A0`, the pseudo-table `Ct` of one `i64` column and the sides `R`, `S`, when `A0`
    has `R`'s key and `S`'s value shape. -/
theorem Runs.compLoopBody {A B C : Obj} {A0 Ct R S : TabB} (hRk : ColsOf A R.key) (hRv : ColsOf B R.val)
    (hSk : ColsOf B S.key) (hSv : ColsOf C S.val) (hC : ∃ e, Ct.key = [.atom "" .i64 e])
    (h0k : Cols.shape A0.key = Cols.shape R.key) (h0v : Cols.shape A0.val = Cols.shape S.val) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
      (Plan.compLoopBody [A0, Ct, R, S]) := by
  obtain ⟨L, Y0, h1, -, -, h4⟩ := tab_spec A0
  rw [tabsRegs_eq] at h1
  obtain rfl : A0.regs = L := by simpa using pure_inj h1
  rw [compLoopBody_eq]
  refine (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun z _ => ?_
  unfold Plan.compLoopRest
  refine (Runs.loop (k := Ct.n) fun n' => ?_).bind fun r hr => ?_
  · simp only [Array.size_push, List.size_toArray]
    exact Runs.compRoundB hRk hRv hSk hSv hC h0k h0v _ _ _
  · have hl : (r.toList.take A0.regs.length).length = A0.regs.length := by
      simp only [List.length_take, Array.length_toList, hr, Array.size_push, List.size_toArray]; omega
    obtain ⟨V, hV, -, -, hVk, hVv⟩ := h4 _ (r.toList.drop A0.regs.length) hl
    rw [List.take_append_drop] at hV
    rw [hV]
    simp only [pure_bind]
    exact Runs.pure ⟨hVk.trans h0k, hVv.trans h0v⟩

/-- `compLoopBody` runs on every tables of the shapes of `A0`, `Ct`, `R`, `S` (`funT`'s parameters). -/
theorem Runs.compLoopBodyOf {A B C : Obj} {A0 Ct R S : TabB} (hRk : ColsOf A R.key) (hRv : ColsOf B R.val)
    (hSk : ColsOf B S.key) (hSv : ColsOf C S.val) (hC : ∃ e, Ct.key = [.atom "" .i64 e])
    (h0k : Cols.shape A0.key = Cols.shape R.key) (h0v : Cols.shape A0.val = Cols.shape S.val) :
    ∀ Us, Us.map (fun U => (Cols.shape U.key, Cols.shape U.val)) =
      [A0, Ct, R, S].map (fun T => (Cols.shape T.key, Cols.shape T.val)) →
      Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val) (Plan.compLoopBody Us) := by
  intro Us hsh
  rcases Us with _ | ⟨A1, _ | ⟨C1, _ | ⟨R1, _ | ⟨S1, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hsh
  obtain ⟨⟨a1, a2⟩, ⟨c1, -⟩, ⟨r1, r2⟩, ⟨s1, s2⟩⟩ := hsh
  obtain ⟨e, he⟩ := hC
  rw [he] at c1
  obtain ⟨es, hes, hl⟩ := Cols.shape_atoms (p := "") (t := .i64) (es := [e]) c1
  rcases es with _ | ⟨e', _ | _⟩ <;> simp at hl
  exact (Runs.compLoopBody (ColsOf.shape A hRk r1) (ColsOf.shape B hRv r2) (ColsOf.shape B hSk s1)
    (ColsOf.shape C hSv s2) ⟨e', by simpa using hes⟩ (a1.trans (h0k.trans r1.symm)) (a2.trans (h0v.trans s2.symm))).mono
    fun U hU => ⟨hU.1.trans r1, hU.2.trans s2⟩

/-- `compBlocksB` runs on two tables whose sides are sides of `A`, `B`, `C`. -/
theorem Runs.compBlocksB {A B C : Obj} {R S : TabB} (hRk : ColsOf A R.key) (hRv : ColsOf B R.val)
    (hSk : ColsOf B S.key) (hSv : ColsOf C S.val) (nb bid : Nat) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
      (Plan.compBlocksB R S nb bid) := by
  have hsh : ∀ {V : TabB} {Q : TabB → Prop} {K W : Cols}, (∃ U, Q U ∧ Cols.shape V.key = Cols.shape U.key ∧
      Cols.shape V.val = Cols.shape U.val) → (∀ U, Q U → Cols.shape U.key = Cols.shape K ∧
      Cols.shape U.val = Cols.shape W) → Cols.shape V.key = Cols.shape K ∧ Cols.shape V.val = Cols.shape W :=
    fun ⟨U, q, v1, v2⟩ h => ⟨v1.trans (h U q).1, v2.trans (h U q).2⟩
  rw [compBlocksB_eq]
  refine (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.guard _ _ _).bind fun _ _ =>
    (Runs.lit _).bind fun _ _ => (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.clampB _ _ _).bind fun c _ => ?_
  refine (Runs.funT (Q := fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
    (fun Us hs => ?_) fun m Us hU => (Typed.compBlocksBody hU).mono fun _ _ => trivial).mono fun V h => hsh h fun _ q => q
  rcases Us with _ | ⟨C1, _ | ⟨R1, _ | ⟨S1, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hs
  obtain ⟨⟨c1, -⟩, ⟨r1, r2⟩, ⟨s1, s2⟩⟩ := hs
  obtain ⟨es, hes, hl⟩ := Cols.shape_atoms (p := "") (t := .i64) (es := [c]) c1
  rcases es with _ | ⟨e, _ | _⟩ <;> simp at hl
  have hC : ∃ e, C1.key = [.atom "" .i64 e] := ⟨e, by simpa using hes⟩
  have hRk1 := ColsOf.shape A hRk r1
  have hRv1 := ColsOf.shape B hRv r2
  have hSk1 := ColsOf.shape B hSk s1
  have hSv1 := ColsOf.shape C hSv s2
  unfold Plan.compBlocksBody
  refine (Runs.lit _).bind fun _ _ => (Runs.lit _).bind fun _ _ => (Runs.compBlkB hC hRv1 hSk1 _).bind fun A0 hA0 =>
    (Runs.call1 _ (by rfl)).bind fun _ _ => (Runs.iteT (Runs.pure hA0)
      ((Runs.funT (Runs.compLoopBodyOf hRk1 hRv1 hSk1 hSv1 hC hA0.1 hA0.2)
        fun m Us hU => (Typed.compLoopBody hU).mono fun _ _ => trivial).mono fun V h => hsh h fun _ q => q)
      (fun _ => Typed.pure trivial)
      (fun _ => (Typed.funTNS (b := Plan.compLoopBody) (fun _ hU => (Typed.compLoopBody hU).mono fun _ _ => trivial) compLoopBody_ns).mono
        fun _ _ => trivial)).mono fun U hU => ⟨hU.1.trans r1, hU.2.trans s2⟩

theorem Runs.compCutBlocksB {A B C : Obj} {R S : TabB} (hRk : ColsOf A R.key) (hRv : ColsOf B R.val)
    (hSk : ColsOf B S.key) (hSv : ColsOf C S.val) (bound : Nat) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Runs I (fun U => Cols.shape U.key = Cols.shape R.key ∧ Cols.shape U.val = Cols.shape S.val)
      (Plan.compCutBlocksB bound R S x) := by
  unfold Plan.compCutBlocksB
  refine (Runs.compCutsB _ _ _).bind fun q _ => ?_
  obtain ⟨nb, bid⟩ := q
  exact Runs.compBlocksB hRk hRv hSk hSv nb bid


/-- `compBlocksB_builds`' block premises `hk`, `hU` at `nb` blocks of the words `X`; its `he` is
    `CompLoopRuns.of_runs` of `Runs.compLoopBodyOf`. -/
def BlocksPre (A B C : Obj) (R : Tab A B) (S : Tab B C) (nb : Nat) (X : Arr .i64 R.n) : Prop :=
  (∀ Y : Arr .i64 R.n, X.clampShift (nb - 1).toUInt64 0 = .ok Y → ∀ (jv : USize) (Xb : Tab A C),
    Tab.compBlock R S Y.enc jv.toNat = .ok Xb → ∀ m Rk,
    colMap .first R.n Y.enc Y.enc .i64 .i64 [] [(.eq, jv.toUInt64)] = .ok m → R.keep m = .ok Rk →
    (∀ K sel, whereCol R.n m = .ok (K, sel) → WhereAgree R.n K m sel) ∧ CompPre A B C Rk S ∧ CompPost A B C Rk Xb) ∧
  (∀ Y : Arr .i64 R.n, X.clampShift (nb - 1).toUInt64 0 = .ok Y → ∀ X0,
    Tab.compBlock R S Y.enc 0 = .ok X0 → ∀ i acc Yb Bk, i + 1 < nb →
    (List.range i).foldlM (fun acc j => do (← acc.pack).union (← Tab.compBlock R S Y.enc (j + 1))) X0 = .ok acc →
    acc.pack = .ok Yb → Tab.compBlock R S Y.enc (i + 1) = .ok Bk → UnionPre Yb Bk)

/-! ### `compWithB` builds `Tab.compGroups` then `Tab.compFrom` -/

/-- `compWithB`'s plan function on the sides `R`, `S`, named. -/
def compWithBody (bound : Nat) : List TabB → Bld TabB
  | [R, S] => do compFromWithB bound R S (← groupsB R S)
  | _ => throw "comp: not two tables"

theorem compWithB_eq (bound : Nat) (R S : TabB) : compWithB bound R S = funT [R, S] (compWithBody bound) := rfl

theorem Grows.compFromWithB (bound : Nat) (R S : TabB) (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Grows I (Plan.compFromWithB bound R S x) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  rw [compFromWithB_eq]
  split
  · exact Grows.compFromB _ _ _
  · exact (Grows.prefixB _ _ _).bind fun ⟨_, _⟩ => (Grows.lit _).bind fun _ => (Grows.call1 _ _).bind fun _ =>
      Grows.iteT (Grows.compGroupsT (fun _ _ _ => Grows.compCutBlocksB _ _ _ _) _ _ _)
        (Grows.compGroupsT (fun _ _ _ => Grows.compFromB _ _ _) _ _ _)

theorem Typed.compFromWithB {m bound : Nat} {R S : TabB} {x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    (hR : AllGe m R.regs) (hS : AllGe m S.regs) (hx : AllGe m (reg8 x)) :
    Typed m (fun U => AllGe m U.regs) (Plan.compFromWithB bound R S x) := by
  obtain ⟨N, p, g, f, K, cR, cS, w⟩ := x
  rw [compFromWithB_eq]
  split
  · exact Typed.compFromB hR hS hx
  · have hx' := hx
    simp only [reg8, AllGe, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx'
    obtain ⟨-, -, -, -, hK, -, -, hw⟩ := hx'
    exact (Typed.prefixB hK hw).bind fun ⟨_, _⟩ ⟨_, hT⟩ => (Typed.lit _).bind fun l hl =>
      (Typed.call1 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)).bind fun c hc =>
      Typed.iteT hc (Typed.compGroupsT hR hS hx fun _ _ _ hR hS hx => Typed.compCutBlocksB hR hS hx)
        (Typed.compGroupsT hR hS hx fun _ _ _ hR hS hx => Typed.compFromB hR hS hx)

theorem Grows.compWithBody (bound : Nat) (Us : List TabB) : Grows I (Plan.compWithBody bound Us) := by
  rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;> try exact Grows.throw _
  exact (Grows.groupsB R S).bind fun x => Grows.compFromWithB _ _ _ x

theorem Typed.compWithBody {m bound : Nat} {Us : List TabB} (hU : AllGe m (Us.flatMap TabB.regs)) :
    Typed m (fun U => AllGe m U.regs) (Plan.compWithBody bound Us) := by
  rcases Us with _ | ⟨R, _ | ⟨S, _ | ⟨_, _⟩⟩⟩ <;> try exact Typed.throw _
  have g : ∀ T ∈ [R, S], AllGe m T.regs := fun T hT a ha => hU a (List.mem_flatMap.2 ⟨T, hT, ha⟩)
  exact (Typed.groupsB (g R (by simp)) (g S (by simp))).bind fun x hx =>
    Typed.compFromWithB (g R (by simp)) (g S (by simp)) hx

/-- `compGroups`' group count is below `2^63`: `kseen`'s `k` counts first rows among the `N = n + m` rows, which the
    guard of `compGroups` keeps below `2^63`. -/
theorem compGroups_K {A B C : Obj} {R : Tab A B} {S : Tab B C} {Nv Kv : USize} {pv gv fv cRv cSv wv : Enc}
    (h : R.compGroups S = .ok (Nv, pv, gv, fv, Kv, cRv, cSv, wv)) : Kv.toNat < 2 ^ 63 := by
  unfold Tab.compGroups at h
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := except_bind_ok h; cases h
  rename_i hlt
  rw [pure_bind] at h
  obtain ⟨N, hN, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨es, -, h⟩ := except_bind_ok h
  obtain ⟨⟨vs, p⟩, -, h⟩ := except_bind_ok h
  obtain ⟨⟨k, g, f⟩, hk, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, rfl, -⟩ := h
  have hle : k ≤ N.toNat := by
    rw [(Rel.Verify.kseen_ok hk).1]
    unfold Rel.Verify.firstsOf
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hNn := catRows_ok hN
  have hNs := USize.toNat_lt_size N
  rw [USize.toNat_ofNat_of_lt' (by omega)]
  omega

section
open Rel.Verify
/-- **The `max` scan of a group column answers**: the seed `colConst N 0` (as `kscatter .last` over an empty column) and
    any group column `g` of `N` words with no null, which `kseen` and `kscatter` answers are. -/
theorem zMax_ok (N : USize) : ∃ z, kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) N 0 = .ok z ∧
    ∀ g, hasNul g = false → (Enc.raw .i64 N g).size = N.toNat →
      ∃ r, kscan .max false .i64 .i64 N (some z) [(N, z), (N, g)] [] [] = .ok r := by
  obtain ⟨md, pk, hz⟩ := colConst_ok N 0
  rw [Rel.colConst_eq] at hz
  obtain ⟨hzw, hzn⟩ := colConst_plain (by rw [Rel.colConst_eq]; exact hz)
  refine ⟨_, hz, fun g hg sg => ?_⟩
  have sz : ((Enc.foR md pk).raw .i64 N).size = N.toNat := Rel.Verify.raw_size_wf rfl hzw
  refine kscan_post_ok (c := .foR md pk) (cs := [g]) (fun e he => ?_) ?_ (by simp [hzn, hg])
    (Rel.Verify.kscanStream_ne (by decide) _ _ _) rfl (fun x hx i hi a => ⟨_, rfl⟩) (by simp)
  · cases he; rw [raw_u1_foR]; simpa using sz
  · simp [sz, sg]

/-- `kseen`'s group column holds `n` words and no null. -/
theorem kseen_g {n : USize} {es : List (AscKey × Enc)} {k : Nat} {g f : Enc} (h : kseen n es = .ok (k, g, f)) :
    hasNul g = false ∧ (Enc.raw .i64 n g).size = n.toNat := by
  obtain ⟨-, hg, -⟩ := Rel.Verify.kseen_ok h
  rw [hg]
  exact ⟨hasNul_wordsFoR _, by rw [(wordsFoR_closed _ (by simp)).2.1]; simp⟩

/-- **`CanOK` holds** of every table: the `max` scan over `kseen`'s groups (`zMax_ok`). -/
theorem canOK_total {A B : Obj} (W : Tab A B) : CanOK W := by
  obtain ⟨z, hz, hr⟩ := zMax_ok W.n
  exact ⟨z, hz, fun _ _ _ _ g _ _ _ hks => hr g (kseen_g hks).1 (kseen_g hks).2⟩

/-- **`UnionPre` holds**, for every pair: `canOK_total` of the concatenation. -/
theorem unionPre_total {A B : Obj} (R S : Tab A B) : UnionPre R S := fun C _ => canOK_total C

/-- **`CompPost` holds**, for every `R` and answer `T'`: `hsub` is `colMap_first_sub`, and `canOK_total` of the
    canonical `W` answers. -/
theorem compPost_total (A B C : Obj) (R : Tab A B) (T' : Tab A C) : CompPost A B C R T' :=
  ⟨fun _ _ _ _ h hk => colMap_first_sub (by simp) h hk, fun W _ => canOK_total W⟩


/-- **`CompPre` holds**, for every `R`, `S`: at `compGroups`' answer the `max` scan of the groups (`zMax_ok`), the
    `colMap .lt` of the grade `p` against `colConst` (`colMap_ok`), `w` without null and the last prefix word below `2^63`
    (`compGroups_rows`). -/
theorem compPre_total (A B C : Obj) (R : Tab A B) (S : Tab B C) : CompPre A B C R S := by
  intro N p g f K cR cS wc h
  have hrows := compGroups_rows h
  dsimp only [Tab.compGroups] at h
  split at h; · cases h
  rw [pure_bind] at h
  obtain ⟨N0, hcat, h⟩ := except_bind_ok h; try dsimp only at h
  obtain ⟨z, hz, h⟩ := except_bind_ok h
  obtain ⟨es, hes, h⟩ := except_bind_ok h
  obtain ⟨⟨vs, p0⟩, hasc, h⟩ := except_bind_ok h; try dsimp only at h
  obtain ⟨⟨k, g0, f0⟩, hseen, h⟩ := except_bind_ok h; try dsimp only at h
  obtain ⟨lt, hlt, h⟩ := except_bind_ok h
  obtain ⟨cR0, hcR, h⟩ := except_bind_ok h
  obtain ⟨c1, hc1, h⟩ := except_bind_ok h
  obtain ⟨cnt, hcnt, h⟩ := except_bind_ok h
  obtain ⟨cS0, hcS, h⟩ := except_bind_ok h
  obtain ⟨w0, hw, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨hN, hp, hg, -, hK, -, -, hwc⟩ := h
  subst hN hp hg hK hwc
  obtain ⟨cs, hcs, hpg, -⟩ := kasc_grade hasc (ValsB.cols_wf _ hes)
  obtain ⟨hperm, -⟩ := Rel.Verify.ascGrade_spec N0.toNat (ascKeys N0 es)
  obtain ⟨cs2, hcs2, r2, hr2, wss2, hw2, ns2, hn2, hvs2, hpd⟩ := kasc_ok hasc
  obtain ⟨z0, hz0, hr⟩ := zMax_ok N0
  refine ⟨⟨z0, hz0, hr g0 (kseen_g hseen).1 (kseen_g hseen).2⟩, ?_, (colMap_closed (by lockstep) hw).2.2,
    fun P hP h0 => ((hrows.2 P hP).2 h0)⟩
  obtain ⟨md, pk, hk⟩ := colConst_ok N0 R.n.toUInt64
  refine ⟨_, hk, colMap_ok rfl ?_ (by rw [colConst_raw hk]; simp) (by rw [hpd]; exact hasNul_wordsFoR _)
    (colConst_plain hk).2 (fun i hi c => ⟨_, rfl⟩)⟩
  rw [hpg]; simp [hperm.length_eq]


private theorem filterAt (f : Nat → Bool) {n i : Nat} (hi : i < n) (hf : f i) :
    ∃ h : ((List.range i).filter f).length < ((List.range n).filter f).length,
      ((List.range n).filter f)[((List.range i).filter f).length] = i := by
  have hp : ((List.range (i + 1)).filter f) <+: ((List.range n).filter f) := List.IsPrefix.filter f
    (List.prefix_iff_eq_take.2 (by rw [List.length_range, List.take_range, Nat.min_eq_left (by omega)]))
  have hl : (List.range (i + 1)).filter f = (List.range i).filter f ++ [i] := by
    rw [List.range_succ, List.filter_append]; simp [hf]
  have hlt : ((List.range i).filter f).length < ((List.range (i + 1)).filter f).length := by rw [hl]; simp
  exact ⟨Nat.lt_of_lt_of_le hlt hp.length_le, by rw [← hp.getElem hlt]; simp [hl]⟩

theorem whereCol_agree {n K : USize} {m sel : Enc} (sm : (Enc.raw .i64 n m).size = n.toNat) (hN : hasNul m = false)
    (hb : ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 < 2) (h : whereCol n m = .ok (K, sel)) :
    WhereAgree n K m sel := by
  have hspec := whereCol_spec h hb
  unfold whereCol at h
  have hB : n.toNat < min (USize.size - 1) (2 ^ 63) := by
    refine Classical.byContradiction fun hn => ?_; simp only [hn, if_false] at h; cases h
  simp only [hB, if_true, Bind.bind, Except.bind, Functor.map, Except.map] at h
  repeat (split at h; · cases h)
  rename_i _ z hz _ sk hsk _ d hd _ e he _ o' ho'
  obtain ⟨hK, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  rw [hK] at he ho'
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hUS : USize.size = 2 ^ System.Platform.numBits := rfl
  have hc64 : ∀ a, a < 2 ^ 63 → a.toUInt64.toNat = a := fun a ha => by simp; omega
  obtain ⟨f, hf⟩ : ∃ f : Nat → Bool, f = fun i => decide ((Enc.raw .i64 n m)[i]?.getD 0 ≠ 0) := ⟨_, rfl⟩
  have hspec' : (Enc.raw .i64 K o').toList.map UInt64.toNat = (List.range n.toNat).filter f := by
    rw [hf]; exact hspec
  obtain ⟨C, hC⟩ : ∃ C : Nat → Nat, C = fun a => ((List.range a).filter f).length := ⟨_, rfl⟩
  have hbit : ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 = if f i then 1 else 0 := by
    intro i hi
    have h2 := UInt64.lt_iff_toNat_lt.1 (hb i hi)
    rw [hf]
    by_cases h0 : (Enc.raw .i64 n m)[i]?.getD 0 = 0
    · simp [h0]
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, if_true]
      have : ((Enc.raw .i64 n m)[i]?.getD 0).toNat ≠ 0 := fun e0 => h0 (UInt64.toNat_inj.1 (by simpa using e0))
      apply UInt64.toNat_inj.1; simp at h2 ⊢; omega
  have hstep : ∀ a, C (a + 1) = C a + if f a then 1 else 0 := fun a => by
    rw [hC]; dsimp only; rw [List.range_succ, List.filter_append, List.length_append]; by_cases hfa : f a <;> simp [hfa]
  have hCle : ∀ a, C a ≤ a := fun a => by
    rw [hC]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hmono : ∀ a a', a ≤ a' → C a ≤ C a' := fun a a' h => by
    rw [hC]; exact (List.IsPrefix.filter f (List.prefix_iff_eq_take.2
      (by rw [List.length_range, List.take_range, Nat.min_eq_left h]))).length_le
  have hsk' : kscan .add false .i64 .i64 n (some z) [(n, z), (n, m)] = .ok sk := hsk
  have hP : colPrefix .add n m = .ok sk.1 := by
    unfold colPrefix; simp only [hz, hsk', Bind.bind, Except.bind, pure, Except.pure]
  have hsum : ∀ a, ((List.range a).map fun G => if f G then 1 else 0).sum = C a := by
    intro a; induction a with
    | zero => rw [hC]; rfl
    | succ a ih => rw [hstep, ← ih, List.range_succ, List.map_append, sum_append_nat]; simp
  have hs : ∀ i < n.toNat, (Enc.raw .i64 n sk.1)[i]?.getD 0 = (C (i + 1)).toUInt64 := fun i hi => by
    rw [colPrefix_add_sum hP (fun G => if f G then 1 else 0)
      (fun G hG => by rw [hbit G hG]; by_cases hfg : f G <;> simp [hfg]) i hi, hsum]
  have hk : sk.2.getD 0 = (C n.toNat).toUInt64 := by
    rw [kscan_last (w := 8) rfl (kscanStream_ne (by decide) _ _ _) (Or.inl rfl) hsk']
    simp only [Bool.false_eq_true, if_false]
    rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
    · rw [h0, hC]; simp [(colPrefix_raw hP).2.1, h0]
    · have := hs (n.toNat - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at this
      rw [← this, Array.getElem?_eq_getElem (by rw [(colPrefix_raw hP).2.1]; omega)]
  have hKn : K.toNat = C n.toNat := by
    rw [← hK, hk, hc64 _ (by have := hCle n.toNat; omega)]
    exact USize.toNat_ofNat_of_lt' (by have := hCle n.toNat; omega)
  have hnK : K.toNat ≤ n.toNat := by rw [hKn]; exact hCle _
  have hK1 : (K.toNat + 1).toUSize = K + 1 := by
    apply USize.toNat_inj.1
    rw [USize.toNat_ofNat_of_lt' (by omega), USize.toNat_add]; simp; exact (Nat.mod_eq_of_lt (by omega)).symm
  have hK1' : (K + 1).toNat = K.toNat + 1 := by rw [← hK1]; exact USize.toNat_ofNat_of_lt' (by omega)
  rw [hK1] at he ho'
  have hsN : hasNul sk.1 = false := (kscan_lock_closed (kscanStream_ne (by decide) _ _ _) (Or.inl rfl) hsk').2.2
  have hpos : ∀ n : USize, ∀ k < n.toNat, (Enc.raw .i64 n (.pos : Enc))[k]?.getD 0 = k.toUInt64 := fun n k hk => by
    simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, hk, if_true, Option.map_some, Option.getD_some]
  -- the destinations `d` and the cells `e` of `whereCol`'s own route
  have hdv : ∀ i < n.toNat, (Enc.raw .i64 n d)[i]?.getD 0 = (C i).toUInt64 := by
    intro i hi
    have := (colMap_raw hd).2.2.2 i hi
    rw [hs i hi, hbit i hi, hstep] at this
    simp only [Op.eval, Except.ok.injEq] at this
    rw [← this]
    cases f i
    · simp
    · show UInt64.ofNat (C i + 1) - 1 = UInt64.ofNat (C i); rw [UInt64.ofNat_add]; simp
  obtain ⟨-, -, -, hws, -, -, hlast⟩ := raw_scatter n d .pos _ 0 e rfl he
  have hcell : ∀ i < n.toNat, f i → (Enc.raw .i64 (K + 1) e)[C i]? = some i.toUInt64 := by
    intro i hi hfi
    have := hlast i hi fun k' h1 h2 e' => by
      rw [hdv k' h2, hdv i hi] at e'
      have := congrArg UInt64.toNat e'
      rw [hc64 _ (by have := hCle k'; omega), hc64 _ (by have := hCle i; omega)] at this
      have := hmono (i + 1) k' h1; rw [hstep, if_pos hfi] at this; omega
    rwa [hdv i hi, hc64 _ (by have := hCle i; omega), hpos n i hi] at this
  -- the second route: `ix = b * s`, kept row `i` goes to cell `C (i + 1)`, dropped rows to cell `0`
  obtain ⟨ix, hix⟩ := colMap_ok (op := .mul) (n := n) (a := m) (b := sk.1) (t := .i64) rfl sm (colPrefix_raw hP).2.1 hN
    hsN (fun _ _ _ => ⟨_, rfl⟩)
  obtain ⟨ixf, hixk⟩ := colMap_kscan hix
  have hixc := colMap_closed (by lockstep) hix
  have hixv : ∀ i < n.toNat, (Enc.raw .i64 n ix)[i]?.getD 0 = if f i then (C (i + 1)).toUInt64 else 0 := by
    intro i hi
    have := (colMap_raw hix).2.2.2 i hi
    rw [hs i hi, hbit i hi] at this
    simp only [Op.eval, Except.ok.injEq] at this
    rw [← this]; cases f i <;> simp
  obtain ⟨ix1, hix1⟩ := kscatter_ok (op := .last) (m := n) (ix := ix) (e := .pos) (n := K + 1) (fill := 0) hixc.1 trivial
    hixc.2.2 rfl (fun _ _ _ => ⟨_, rfl⟩) (fun k hk => by
      rw [hixv k hk, hK1', hKn]
      have := hmono (k + 1) n.toNat hk
      split
      · rw [hc64 _ (by have := hCle (k + 1); omega)]; omega
      · simp)
  obtain ⟨-, -, -, hws1, -, -, hlast1⟩ := raw_scatter n ix .pos _ 0 ix1 rfl hix1
  have hcell1 : ∀ i < n.toNat, f i → (Enc.raw .i64 (K + 1) ix1)[C i + 1]? = some i.toUInt64 := by
    intro i hi hfi
    have hCi : C (i + 1) = C i + 1 := by rw [hstep]; simp [hfi]
    have := hlast1 i hi fun k' h1 h2 e' => by
      rw [hixv k' h2, hixv i hi, if_pos hfi] at e'
      have hCk := hCle (k' + 1)
      have hCi' := hCle (i + 1)
      split at e'
      · rename_i hfk
        have h5 := congrArg UInt64.toNat e'
        rw [hc64 _ (by omega), hc64 _ (by omega)] at h5
        have h6 := hmono (i + 1) k' h1; have h7 := hstep k'; rw [if_pos hfk] at h7; omega
      · have := congrArg UInt64.toNat e'
        rw [hc64 _ (by omega)] at this; simp at this; omega
    rwa [hixv i hi, if_pos hfi, hCi, hc64 _ (by have := hCle i; omega), hpos n i hi] at this
  -- the cut column `1 … K` and the gather
  obtain ⟨mz, pz, hz2⟩ := colConst_ok K 0
  obtain ⟨mo, po, ho1⟩ := colConst_ok K 1
  have zl := colConst_plain hz2
  have ol := colConst_plain ho1
  have sz := colConst_raw hz2
  have so := colConst_raw ho1
  obtain ⟨cr, hcr⟩ := kscan_ok (op := .add) (rev := false) (s := .i64) (t := .i64) (n := K) (seg := some (.foR mz pz))
    (c := .foR mz pz) (cs := [.foR mo po]) (fun _ h => by cases h; simp [Enc.raw]) (by simp [sz, so])
    (by simp [zl.2, ol.2]) (kscanStream_ne (by decide) _ _ _) rfl (by simp [Op.eval])
  have hcr' : kscan .add false .i64 .i64 K (some (.foR mz pz)) [(K, .foR mz pz), (K, .foR mo po)] [] [] = .ok cr := hcr
  have hP2 : colPrefix .add K (.foR mo po) = .ok cr.1 := by
    unfold colPrefix; simp only [hz2, hcr', Bind.bind, Except.bind, pure, Except.pure]
  have cutv : ∀ G < K.toNat, (Enc.raw .i64 K cr.1)[G]?.getD 0 = (G + 1).toUInt64 := fun G hG => by
    rw [colPrefix_add_sum hP2 (fun _ => 1) (fun G' hG' => by rw [so, Array.getElem?_replicate, if_pos hG']; rfl) G hG]
    have : ((List.range (G + 1)).map fun _ => 1).sum = G + 1 := by
      generalize G + 1 = N
      induction N with
      | zero => rfl
      | succ N ih => simp [List.range_succ, ih]
    rw [this]
  have hcl := colPrefix_closed hP2
  obtain ⟨w, hw⟩ := kgather_ok (m := K) (n := K + 1) (ix := cr.1) (e := ix1) hcl.1 (kscatter_closed hix1).1 hcl.2.2
    (fun k hk => by rw [cutv k hk, hK1', hc64 _ (by omega)]; omega)
  -- both gathers are `wordsFoR` of the kept rows
  have hex : ∀ c < K.toNat, ∃ j < n.toNat, f j ∧ C j = c := by
    intro c hc
    have hpw := List.pairwise_iff_getElem.1 ((List.pairwise_lt_range (n := n.toNat)).filter f)
    have h2 : c < ((List.range n.toNat).filter f).length := by rw [hKn, hC] at hc; exact hc
    have hj := List.getElem_mem h2
    rw [List.mem_filter, List.mem_range] at hj
    obtain ⟨hlt, hat⟩ := filterAt f hj.1 hj.2
    refine ⟨_, hj.1, hj.2, ?_⟩
    rw [hC]; dsimp only
    rcases Nat.lt_trichotomy ((List.range ((List.range n.toNat).filter f)[c]).filter f).length c with h | h | h
    · have := hpw _ _ hlt h2 h; rw [hat] at this; omega
    · exact h
    · have := hpw _ _ h2 hlt h; rw [hat] at this; omega
  have hwe : w = o' := by
    rw [kgather_plain hw (kscatter_plain hix1 rfl), kgather_plain ho' (kscatter_plain he rfl)]
    congr 1
    apply Array.ext
    · rw [Array.size_map, Array.size_map, (colPrefix_raw hP2).2.1]; simp [Enc.raw]
    · intro c h1 h2
      have hcK : c < K.toNat := by simpa [(colPrefix_raw hP2).2.1] using h1
      obtain ⟨j, hjn, hfj, hCj⟩ := hex c hcK
      have l1 : (Enc.raw .i64 K cr.1)[c]'(by rw [(colPrefix_raw hP2).2.1]; exact hcK) = (c + 1).toUInt64 := by
        have := cutv c hcK
        rwa [Array.getElem?_eq_getElem (by rw [(colPrefix_raw hP2).2.1]; exact hcK), Option.getD_some] at this
      have l2 := hcell1 j hjn hfj
      have l3 := hcell j hjn hfj
      rw [hCj] at l2 l3
      have hpc : (Enc.raw .i64 K Enc.pos)[c]'(by simp [Enc.raw]; omega) = c.toUInt64 := by simp [Enc.raw]
      rw [Array.getElem_map, Array.getElem_map, l1, hpc, hc64 _ (by omega), hc64 _ (by omega), l2, l3]
  subst hwe
  refine ⟨z, sk.1, ix, ix1, .foR mz pz, .foR mo po, cr.1, sk.2, ixf, cr.2, sk.2.getD 0, ?_, hsk', ?_, ?_, hixk, hix1, ?_, ?_,
    hcr', hw, fun e _ => enc_get_put e⟩
  · rw [← Rel.colConst_eq]; exact hz
  · intro hn0
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (kscan_last_isSome (w := 8) rfl (kscanStream_ne (by decide) _ _ _) (Or.inl rfl) hsk' hn0)
    rw [hv]; rfl
  · by_cases h0 : n = 0
    · rw [if_pos h0]
      have : n.toNat = 0 := by rw [h0]; rfl
      have h1 := hk; rw [this, hC] at h1; simp at h1
      rw [← hK, h1]; rfl
    · rw [if_neg h0, ← hK]; exact (USize.ofNat_uInt64ToNat _).symm
  · rw [← Rel.colConst_eq]; exact hz2
  · rw [← Rel.colConst_eq]; exact ho1
end

/-- What `compFromWithB_builds` takes beyond `CompPre`/`CompPost`, at the groups of `R ≫ S`: the block premises at
    the cuts' blocks. The group count below `2^63` is `compGroups_K`; both branch runs are lemmas
    (`Runs.compCutBlocksB`, `Runs.compFromB`). -/
def CompWithPre (A B C : Obj) (bound : Nat) (R : Tab A B) (S : Tab B C) : Prop :=
  ∀ Nv pv gv fv Kv cRv cSv wv, R.compGroups S = .ok (Nv, pv, gv, fv, Kv, cRv, cSv, wv) →
    ∀ nb X, Tab.compCuts bound R.n (Nv, pv, gv, fv, Kv, cRv, cSv, wv) = .ok (some (nb, X)) → BlocksPre A B C R S nb X

/-- the mask `colMap .first … [(.eq, c)]` over a word column is a bit column: size `n`, no null, words `< 2`. -/
theorem eqMask_bits {n : USize} {Y : Arr .i64 n} {c : UInt64} {m : Enc}
    (h : colMap .first n Y.enc Y.enc .i64 .i64 [] [(.eq, c)] = .ok m) :
    (Enc.raw .i64 n m).size = n.toNat ∧ hasNul m = false ∧ ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 < 2 := by
  have hF := nulFree₂ (n := n) Y.plain Y.plain
  obtain ⟨-, -, hs, hw⟩ := colMap_chain h (by lockstep) (by decide) (Or.inr hF)
  refine ⟨hs, (colMap_closed (by lockstep) h (Or.inr hF)).2.2, fun i hi => ?_⟩
  obtain ⟨x, y, v, w, -, -, -, hc, hi'⟩ := hw i hi
  simp only [Kernel.chain, List.foldlM_cons, List.foldlM_nil, bind, Except.bind] at hc
  rw [hi']; simp only [Option.getD_some, if_neg (by decide : ¬ QAtomicType.i64 = QAtomicType.u1)]
  cases he : Op.eq.eval c v with
  | error e => rw [he] at hc; cases hc
  | ok o => rw [he] at hc; cases hc; rw [eval_eq_word he]; split <;> decide

theorem blocksPre_total (A B C : Obj) (R : Tab A B) (S : Tab B C) (nb : Nat) (X : Arr .i64 R.n) :
    BlocksPre A B C R S nb X :=
  ⟨fun _ _ _ _ _ m _ hm _ => ⟨fun _ _ hw => whereCol_agree (eqMask_bits hm).1 (eqMask_bits hm).2.1
    (eqMask_bits hm).2.2 hw, compPre_total _ _ _ _ _, compPost_total _ _ _ _ _⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ _ => unionPre_total _ _⟩

theorem compWithPre_total (A B C : Obj) (bound : Nat) (R : Tab A B) (S : Tab B C) : CompWithPre A B C bound R S :=
  fun _ _ _ _ _ _ _ _ _ nb X _ => blocksPre_total A B C R S nb X

/-- **`compFromWithB` builds `Tab.compFrom bound`**: `R'`, `S'` hold `R`, `S` in `rs`, the registers `x1 … x8`
    `compGroups`' answer. Within `bound` (`compCuts` is `none`) it is `compFromB_builds` with that lemma's kernel
    premises (`hcn` only there); past it `compCutsB_builds` then `compBlocksB_builds` (`hpre` at the cuts' blocks).
    Each `iteT` branch is a plan function of `R'`, `S'` and the groups (`compGroupsT`), typed by `Typed.funTNS` when its
    body is never spliced (`Pushes.compFromB`, `Pushes.compCutBlocksB`); `hrt`/`hre`: the branch not taken runs
    (as G2). `kk` gets no `Ordered`, which `iteT` does not hand on. -/
theorem compFromWithB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (A B C : Obj) {bound : Nat}
    {R : Tab A B} {S : Tab B C} {T : Tab A C} {R' S' : TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {Nv Kv : USize} {pv gv fv cRv cSv wv : Enc} {x1 x2 x3 x4 x5 x6 x7 x8 : Nat} {kk : TabB → Bld (Array Nat)}
    (hP : TabSpecWF I A C Tab.pack (fun T => packT T)) (hRW : R.WF) (hSW : S.WF)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hSk : ColsOf B S'.key) (hSv : ColsOf C S'.val)
    (hR : TabHolds R' R rs) (hS : TabHolds S' S rs)
    (hx : [x1, x2, x3, x4, x5, x6, x7, x8].mapM (fun i => rs[i]?) = some [.size Nv, Reg.put pv, Reg.put gv,
      Reg.put fv, .size Kv, Reg.put cRv, Reg.put cSv, Reg.put wv])
    (hT : Tab.compFrom bound R S (Nv, pv, gv, fv, Kv, cRv, cSv, wv) = .ok T) (hK : Kv.toNat < 2 ^ 63)
    (hwn : hasNul wv = false)
    (hlt : ∀ P, colPrefix .add Kv wv = .ok P → 0 < Kv.toNat → ((P.raw .i64 Kv)[Kv.toNat - 1]?.getD 0).toNat < 2 ^ 63)
    (hrt : BranchRuns I R'.key S'.val (compGroupsT R' S' (x1, x2, x3, x4, x5, x6, x7, x8) (compCutBlocksB bound)))
    (hre : BranchRuns I R'.key S'.val (compGroupsT R' S' (x1, x2, x3, x4, x5, x6, x7, x8) compFromB))
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (Rn : Array Val), Extends rs Rn → (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Cols.shape W.key = Cols.shape R'.key → Cols.shape W.val = Cols.shape S'.val →
      TabHolds W T Rn → ∃ fg', Builds abiOf I fg2 fg' (kk W) Rn out) :
    ∃ fg', Builds abiOf I fg fg' (compFromWithB bound R' S' (x1, x2, x3, x4, x5, x6, x7, x8) >>= kk) rs out := by
  have hsub := (compPost_total A B C R T).1
  have hcn : Tab.compCuts bound R.n (Nv, pv, gv, fv, Kv, cRv, cSv, wv) = .ok none → ∀ W : Tab A C, W.canon = .ok T →
      ∃ z, kscatter .last 0 (wordsFoR #[]) (wordsFoR #[]) W.n 0 = .ok z ∧
      ∀ es vs p k g f, ValsB.cols (A := .prod A C) (W.key, W.val) = .ok es → kasc W.n es = .ok (vs, p) →
        kseen W.n ((es.map (·.1)).zip vs) = .ok (k, g, f) →
        ∃ r, kscan .max false .i64 .i64 W.n (some z) [(W.n, z), (W.n, g)] [] [] = .ok r :=
    fun _ => (compPost_total A B C R T).2
  have hpre : ∀ nb X, Tab.compCuts bound R.n (Nv, pv, gv, fv, Kv, cRv, cSv, wv) = .ok (some (nb, X)) →
      BlocksPre A B C R S nb X := fun nb X _ => blocksPre_total A B C R S nb X
  have hsz : ∀ x : USize, (Reg.get? (Val.size x) : Option USize) = some x := fun _ => rfl
  have hRn : rs[R'.n]? = some (.size R.n) := (mapM_get_cons (l := Cols.regs (R'.key ++ R'.val)) hR).1
  obtain ⟨-, hx'⟩ := mapM_get_cons hx
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨hx5, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨-, hx'⟩ := mapM_get_cons hx'
  obtain ⟨hx8, -⟩ := mapM_get_cons hx'
  unfold Tab.compFrom at hT
  obtain ⟨o, hC, hT⟩ := except_bind_ok hT
  obtain ⟨P, hPw⟩ : ∃ P, colPrefix .add Kv wv = .ok P := by
    unfold Tab.compCuts at hC
    dsimp only at hC
    split at hC
    · cases hC
    · rename_i P hP; exact ⟨P, hP⟩
  obtain ⟨hon, hop⟩ := compCuts_ok hPw hC
  have hcl := colPrefix_closed hPw
  obtain ⟨y, hy⟩ : ∃ y, lastCount Kv P hcl.2.1 hcl.2.2 = y := ⟨_, rfl⟩
  obtain ⟨z0, r0, hz0, hk0, hr0e⟩ := colPrefix_kscan hPw
  have hr0 : Kv ≠ 0 → r0.2.isSome :=
    kscan_last_isSome (w := 8) rfl (Rel.Verify.kscanStream_ne (by decide) _ _ _) (colPrefix_hF hz0 (Or.inl rfl)) hk0
  -- the plan's last word of the prefix sum is `compCuts`' `lastCount`
  have hy63 : y < 2 ^ 63 ∧ (if Kv = 0 then 0 else (r0.2.getD 0).toUSize + 0) = y.toUSize := by
    have hf : ∃ md pk, P = .foR md pk := hr0e ▸ kscan_foR hk0
    by_cases h0 : Kv = 0
    · have := lastCount_eq hcl.2.1 hcl.2.2 hf (x := 0) (by omega) (fun h => by simp [h0] at h) (fun _ => rfl)
      rw [hy] at this; subst this; simp [h0]; rfl
    · have hk : 0 < Kv.toNat := by
        have : Kv.toNat ≠ 0 := fun h => h0 (USize.toNat_inj.mp (by simpa using h))
        omega
      have hl := kscan_last (w := 8) rfl (Rel.Verify.kscanStream_ne (by decide) _ _ _) (colPrefix_hF hz0 (Or.inl rfl)) hk0
      rw [hr0e] at hl
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      have := lastCount_eq hcl.2.1 hcl.2.2 hf (x := ((Enc.raw .i64 Kv P)[Kv.toNat - 1]?.getD 0).toNat)
        (hlt P hPw hk) (fun _ => by simp) (fun h => absurd h (by omega))
      rw [hy] at this
      refine ⟨by rw [this]; exact hlt P hPw hk, ?_⟩
      rw [if_neg h0, hl, this, USize.add_zero, ← USize.ofNat_uInt64ToNat, Nat.toUSize]
  have hs63 : 2 ^ 63 < USize.size := by have := USize.toNat_lt_size (2 ^ 63 : USize); omega
  have htn : ∀ k, k < 2 ^ 63 → k.toUSize.toNat = k := fun k hk => by
    exact USize.toNat_ofNat_of_lt' (by omega)
  by_cases hb : 2 ^ 63 ≤ bound
  · obtain rfl : o = none := hon.2 (by rw [hy]; omega)
    dsimp only at hT
    rw [compFromWithB_eq, if_pos hb]
    exact compFromB_builds h63 A B C hRk hRv hSk hSv hR hS hx hT hwn hlt hsub (hcn hC) hfo
      fun fg2 W ys he hf _ s1 s2 h => hkk fg2 W (rs ++ ys) (fun h => get_app h) he hf s1 s2 h
  rw [compFromWithB_eq, if_neg hb]
  simp only [bind_assoc]
  refine prefixB_builds (by rop) hx5 hx8 hz0 hk0 hr0 hfo ?_
  intro fg2 p0 l0 ys he2 hf2 ho2 _ hl0
  rw [hy63.2] at hl0
  dsimp only
  refine litE fun l R1 hl m1 => ?_
  refine call1E (v := .bit (decide (bound.toUSize < y.toUSize))) (by abiK) rfl (reads_of (l := [l, l0])
    (vs := [.size bound.toUSize, .size y.toUSize]) (by simp [hl, m1 hl0])) (by simp [arg, hsz, Out.out]; rfl) rfl
    fun d R2 hd m2 => ?_
  have hlt' : decide (bound.toUSize < y.toUSize) = decide (bound < y) := by
    simp only [USize.lt_iff_toNat_lt, htn bound (by omega), htn y hy63.1]
  rw [hlt'] at hd
  have hE2 : Extends rs R2 := fun h => m2 (m1 (get_app h))
  have hkk' : ∀ (fg4 : Array Fun × Array Fun) (U : TabB) (ys4 : Array Val), (∃ a, fg4.1 = fg2.1 ++ a) →
      GExt I fg2 fg4 → Cols.shape U.key = Cols.shape R'.key → Cols.shape U.val = Cols.shape S'.val →
      U.regs.mapM (fun i => (R2 ++ ys4)[i]?) = some (.size T.n :: (T.key.regVals ++ T.val.regVals)) →
      ∃ fg', Builds abiOf I fg4 fg' (kk U) (R2 ++ ys4) out := fun fg4 U ys4 e4 g4 s1 s2 h =>
    hkk fg4 U (R2 ++ ys4) (fun h => get_app (hE2 h)) (FExt.trans he2 e4) (hf2.trans g4) s1 s2 h
  rcases o with _ | ⟨nb, X⟩
  · -- within `bound`: the `else` branch, `compFromB`; the `then` branch only runs
    dsimp only at hT
    have hd' : R2[d]? = some (.bit false) := by
      simpa [show ¬ bound < y by have := hon.1 rfl; omega] using hd
    obtain ⟨re, je, n', fg3, hr, h31, h32⟩ := hrt d R2.size fg2 (fun _ => Pure.pure none)
    have hot : Ordered fg3.1 :=
      ((Grows.iteFlat (I := I) (Grows.funT fun _ => Grows.compGroupsT (fun _ _ _ => Grows.compCutBlocksB _ _ _ _) _ _ _))
        _ _ _ hr ho2 (by simp [Instr.callsB])).1
    refine iteT_false_builds (T := T) hRk hSv hd' hr ⟨h31, h32⟩ (fun kt ot hc' => ?_) hkk'
    refine funTab0_builds (Y := T) hot (fun _ => Grows.compGroupsT (fun _ _ _ => Grows.compFromB _ _ _) _ _ _)
      ((Typed.funTNS (fun Us hU => Typed.compGroupsBody (fun _ _ _ hR hS hx =>
        (Typed.compFromB hR hS hx).mono fun _ _ => trivial) hU)
        (compGroupsBody_ns fun R S x _ _ _ _ h => Pushes.ns (Pushes.compFromB R S x) h)).mono fun _ _ => trivial)
      (fun kt' ot' h' => ?_)
      fun fg5 U ys5 _ _ _ s1 s2 h => ⟨fg5, hc' fg5 U (R2 ++ ys5) (fun h => get_app h) s1 s2 h⟩
    refine compGroupsT_builds hRk hRv hSk hSv (mapM_extends hE2 hR) (mapM_extends hE2 hS) (mapM_extends hE2 hx) hot
      (fun _ _ _ => Grows.compFromB _ _ _) (fun _ _ _ _ hR hS hx => (Typed.compFromB hR hS hx).mono fun _ _ => trivial)
      ?_ fun fg5 U ys5 _ _ _ s1 s2 h => ⟨fg5, h' fg5 U (R2 ++ ys5) (fun h => get_app h) (ColsOf.shape A hRk s1)
        (ColsOf.shape C hSv s2) h⟩
    intro R1 S1 y1 y2 y3 y4 y5 y6 y7 y8 Rn _ a1 a2 a3 a4 hR1 hS1 hy kt2 ot2 hc2
    exact compFromB_builds h63 A B C (ColsOf.shape A hRk a1) (ColsOf.shape B hRv a2) (ColsOf.shape B hSk a3)
      (ColsOf.shape C hSv a4) hR1 hS1 hy hT hwn hlt hsub (hcn hC) hot
      fun fg5 W ys5 _ _ _ s1 s2 h => ⟨fg5, hc2 fg5 W (Rn ++ ys5) (fun h => get_app h) (s1.trans a1) (s2.trans a4) h⟩
  · -- past `bound`: the `then` branch, `compCutsB` then `compBlocksB`; the `else` branch only runs
    dsimp only at hT
    have hgt : bound < y := by
      have : ¬ lastCount Kv P hcl.2.1 hcl.2.2 ≤ bound := fun h => by cases hon.2 h
      rw [hy] at this; omega
    have hd' : R2[d]? = some (.bit true) := by simpa [hgt] using hd
    have hpos : 0 < nb := hop nb X rfl
    have hnb63 : nb < 2 ^ 63 := Nat.lt_of_not_le fun h => by
      unfold Tab.compBlocks at hT
      simp only [if_pos h] at hT
      first | cases hT | exact Except.noConfusion hT | simp at hT
    have e : nb.toUSize.toNat = nb := htn nb hnb63
    obtain ⟨hk, hU⟩ := hpre nb X hC
    refine iteT_true_builds (T := T) hRk hSv hd' (fun kt ot hc' => ?_)
      (fun fg1 _ _ => hre d R2.size fg1 (fun _ => Pure.pure none)) hkk'
    refine funTab0_builds (Y := T) ho2
      (fun _ => Grows.compGroupsT (fun _ _ _ => Grows.compCutBlocksB _ _ _ _) _ _ _)
      ((Typed.funTNS (fun Us hU => Typed.compGroupsBody (fun _ _ _ hR hS hx =>
        (Typed.compCutBlocksB hR hS hx).mono fun _ _ => trivial) hU)
        (compGroupsBody_ns fun R S x _ _ _ _ h => Pushes.ns (Pushes.compCutBlocksB bound R S x) h)).mono
        fun _ _ => trivial)
      (fun kt' ot' h' => ?_)
      fun fg5 U ys5 _ _ _ s1 s2 h => ⟨fg5, hc' fg5 U (R2 ++ ys5) (fun h => get_app h) s1 s2 h⟩
    refine compGroupsT_builds hRk hRv hSk hSv (mapM_extends hE2 hR) (mapM_extends hE2 hS) (mapM_extends hE2 hx) ho2
      (fun _ _ _ => Grows.compCutBlocksB _ _ _ _)
      (fun _ _ _ _ hR hS hx => (Typed.compCutBlocksB hR hS hx).mono fun _ _ => trivial)
      ?_ fun fg5 U ys5 _ _ _ s1 s2 h => ⟨fg5, h' fg5 U (R2 ++ ys5) (fun h => get_app h) (ColsOf.shape A hRk s1)
        (ColsOf.shape C hSv s2) h⟩
    intro R1 S1 y1 y2 y3 y4 y5 y6 y7 y8 Rn _ a1 a2 a3 a4 hR1 hS1 hy kt2 ot2 hc2
    have hR1n : Rn[R1.n]? = some (.size R.n) := (mapM_get_cons (l := Cols.regs (R1.key ++ R1.val)) hR1).1
    unfold compCutBlocksB
    simp only [bind_assoc]
    refine compCutsB_builds hR1n hy hK hC ho2 ?_
    intro fg5 a b R5 he5 hf5 ho5 hE5 ha hb5
    dsimp only
    exact compBlocksB_builds hc h63 A B C (nv := nb.toUSize) hP hRW hSW (ColsOf.shape A hRk a1) (ColsOf.shape B hRv a2)
      (ColsOf.shape B hSk a3) (ColsOf.shape C hSv a4) (mapM_extends hE5 hR1) (mapM_extends hE5 hS1) ha hb5
      (by rw [e]; exact hpos) (by rw [e]; exact hT) (by rw [e]; exact hk) (by rw [e]; exact hU)
      (fun _ cn cr R3 S3 b1 b2 b3 b4 => CompLoopRuns.of_runs fun A0 h0k h0v =>
        Runs.compLoopBodyOf (ColsOf.shape A hRk (b1.trans a1)) (ColsOf.shape B hRv (b2.trans a2))
          (ColsOf.shape B hSk (b3.trans a3)) (ColsOf.shape C hSv (b4.trans a4)) ⟨cr, rfl⟩ h0k h0v)
      ho5 fun fg6 W Rn6 ext _ _ _ s1 s2 h => ⟨fg6, hc2 fg6 W Rn6 (fun h => ext (hE5 h)) (s1.trans a1) (s2.trans a4) h⟩

/-- **`compWithB` builds `compGroups` then `Tab.compFrom bound`**: `R'`, `S'` hold `R`, `S` in `rs`; the kernel premises
    are `CompPre`, `CompPost` and `CompWithPre`; `kk` continues on a table of `R'`'s key and `S'`'s value shape holding
    `T`. -/
theorem compWithB_builds (hc : CatOff) (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) (A B C : Obj) {bound : Nat}
    {R : Tab A B} {S : Tab B C} {T : Tab A C} {R' S' : TabB} {fg : Array Fun × Array Fun} {rs out : Array Val}
    {kk : TabB → Bld (Array Nat)} (hP : TabSpecWF I A C Tab.pack (fun T => packT T)) (hRW : R.WF) (hSW : S.WF)
    (hRk : ColsOf A R'.key) (hRv : ColsOf B R'.val) (hSk : ColsOf B S'.key) (hSv : ColsOf C S'.val)
    (hR : TabHolds R' R rs) (hS : TabHolds S' S rs) (hT : (R.compGroups S >>= Tab.compFrom bound R S) = .ok T)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → Cols.shape W.key = Cols.shape R'.key → Cols.shape W.val = Cols.shape S'.val →
      TabHolds W T (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (compWithB bound R' S' >>= kk) rs out := by
  rw [compWithB_eq]
  obtain ⟨Us, hUs, hsh, hreg⟩ := tabsAt_range [R', S'] rs.size []
  rw [List.append_nil] at hUs
  have hpv : ([R', S'].flatMap TabB.regs).mapM (fun i => rs[i]?) = some (tabVals R ++ tabVals S) := by
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mapM_append]
    unfold TabHolds at hR hS
    rw [hR, hS]; rfl
  have hall := mapM_range_append rs (tabVals R ++ tabVals S)
  rw [← mapM_get_length hpv, ← hreg] at hall
  have hge : AllGe rs.size (Us.flatMap TabB.regs) := fun a ha => by
    rw [hreg] at ha; exact (List.mem_range'_1.1 ha).1
  obtain ⟨U1, U2, rfl⟩ : ∃ U1 U2, Us = [U1, U2] := by
    have hl : Us.length = 2 := by simpa using congrArg List.length hsh
    rcases Us with _ | ⟨U1, _ | ⟨U2, _ | ⟨U3, Us⟩⟩⟩ <;> simp at hl
    exact ⟨U1, U2, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hsh
  obtain ⟨⟨s1k, s1v⟩, ⟨s2k, s2v⟩⟩ := hsh
  have hA1k := ColsOf.shape A hRk s1k
  have hA1v := ColsOf.shape B hRv s1v
  have hB2k := ColsOf.shape B hSk s2k
  have hC2v := ColsOf.shape C hSv s2v
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hall
  obtain ⟨hU1, hU2⟩ := mapM_split (by rw [TabB.regs_length hA1k hA1v R]) hall
  refine funTab_builds (.shape hRk) (.shape hSv) (fun _ => reads_of hpv) hUs hfo
    (fun Ts => Grows.compWithBody bound Ts) ((Typed.compWithBody hge).mono fun _ _ => trivial) (fun kt ot h' => ?_) hkk
  obtain ⟨⟨Nv, pv, gv, fv, Kv, cRv, cSv, wv⟩, hG, hT'⟩ := except_bind_ok hT
  obtain ⟨hz, hn, hwn, hlt⟩ := compPre_total A B C R S _ _ _ _ _ _ _ _ hG
  have hK := compGroups_K hG
  unfold compWithBody
  simp only [bind_assoc]
  refine groupsB_builds hc h63 A B C hA1k hA1v hB2k hC2v hU1 hU2 hG hz hn hfo ?_
  intro fg2 Rn a b c d e f' g' h he hf ho hext hread
  have hrt := BranchRuns.compGroupsT (I := I) (x := (a, b, c, d, e, f', g', h))
    (fun _ _ y a1 a2 a3 a4 => Runs.compCutBlocksB (I := I) (ColsOf.shape A hRk (a1.trans s1k)) (ColsOf.shape B hRv (a2.trans s1v))
      (ColsOf.shape B hSk (a3.trans s2k)) (ColsOf.shape C hSv (a4.trans s2v)) bound y)
    (fun _ _ _ _ hR hS hy => Typed.compCutBlocksB hR hS hy)
    fun R S y _ _ _ _ h => Pushes.ns (Pushes.compCutBlocksB bound R S y) h
  have hre := fun {R1 S1 : TabB} => BranchRuns.compGroupsT (I := I) (R1 := R1) (S1 := S1) (x := (a, b, c, d, e, f', g', h))
    (fun R S y _ _ _ _ => Runs.compFromB R S y)
    (fun _ _ _ _ hR hS hy => Typed.compFromB hR hS hy)
    fun R S y _ _ _ _ h => Pushes.ns (Pushes.compFromB R S y) h
  exact compFromWithB_builds hc h63 A B C hP hRW hSW hA1k hA1v hB2k hC2v (mapM_extends hext hU1) (mapM_extends hext hU2)
    hread hT' hK hwn hlt hrt hre ho
    fun fg3 W Rn' ext _ _ s1 s2 h => ⟨fg3, h' fg3 W Rn' (fun h => ext (hext h)) (s1.trans s1k) (s2.trans s2v) h⟩

/-- `compPairs` is `compGroups` then `compFrom blockRows`: below `L.n · S.n ≤ blockRows` (`compWith`'s `compOne`
    branch) the cuts are one block (`compCuts_none`), so `compWithB`, which does not repeat that test, takes
    `compExpand` there too. -/
theorem compPairs_eq_compFrom {A B C : Obj} {L : Tab A B} {S : Tab B C} {T : Tab A C} (h : Tab.compPairs L S = .ok T) :
    (L.compGroups S >>= Tab.compFrom Tab.blockRows L S) = .ok T := by
  unfold Tab.compPairs at h
  split at h
  · unfold Tab.comp Tab.compWith at h
    split at h
    · rename_i hb
      unfold Tab.compOne at h
      obtain ⟨x, hx, h⟩ := except_bind_ok h
      have hf : Tab.compFrom Tab.blockRows L S x = Tab.compExpand L S x := by
        simp only [Tab.compFrom, compCuts_none hb hx]; rfl
      rw [hx]; show Tab.compFrom Tab.blockRows L S x = _; rw [hf]; exact h
    · exact h
  · obtain ⟨x, hx, h⟩ := except_bind_ok h
    obtain ⟨k, hk, h⟩ := except_bind_ok h
    split at h
    · cases h
    · simpa only [hx, bind, Except.bind] using h

/-- **`comp` builds `Tab.compPairs`** (what `pairB` runs): a table `L` of `a`-key and `b`-value columns in registers,
    `S` of `b` and `c`; `kk` continues on a table of `a` and `c` columns holding the answer `T`. No kernel premise is taken:
    `CompPre`, `CompPost`, `CompWithPre` hold for all (`compPre_total`, `compPost_total`, `compWithPre_total`). -/
def CompPairsSpec (I : Array Fun × Array Fun → Prop) (comp : TabB → TabB → Bld TabB) (a b c : Obj) : Prop := ∀ {fg : Array Fun × Array Fun} {L : Tab a b}
    {S : Tab b c} {T : Tab a c} {TL TS : TabB} {rs out : Array Val} {kk : TabB → Bld (Array Nat)}, ColsOf a TL.key →
    ColsOf b TL.val → ColsOf b TS.key → ColsOf c TS.val →
    TL.regs.mapM (fun i => rs[i]?) = some (.size L.n :: (L.key.regVals ++ L.val.regVals)) →
    TS.regs.mapM (fun i => rs[i]?) = some (.size S.n :: (S.key.regVals ++ S.val.regVals)) →
    L.WF → S.WF → Tab.compPairs L S = .ok T →
    Ordered fg.1 →
    (∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) → GExt I fg fg2 →
      Ordered fg2.1 → ColsOf a U.key → ColsOf c U.val →
      U.regs.mapM (fun i => (rs ++ ys)[i]?) = some (.size T.n :: (T.key.regVals ++ T.val.regVals)) →
      ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) →
    ∃ fg', Builds abiOf I fg fg' (comp TL TS >>= kk) rs out

end Rel.Lang.Plan
