module

public import Rel.RepCols
public import Rel.Run.Bits
public import Rel.Run.Power
public import Rel.Run.Asc
public import Rel.Run.Fix
public import Rel.RepTabDiv

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! **`Tab.WF` kept by each `Tab` op** (PLAN 8.5): an op's output sides are `ValsB.gather`ed, `ValsB.concat`ed or
`Vals.nub`bed from its inputs' sides (`Vals.gather_wf`, `Vals.concat_wf`, `Tab.canon_wf`), or are sides of no row
(`Vals.none_wf`), so a cell of its output is a cell of an input. These are the base the switch of `Rel.Wf`'s `tab`
case to `Tab.WF` stands on: each op's `_wf` lemma there is one of these. -/

namespace Rel
open  Rel.Kernel Rel.Verify Enc

/-! ### The bit-matrix and division ops -/

/-- **`Vals.code2`'s joined side keeps `Vals.WF`**: the concatenation of the two (`Vals.concat_wf`). -/
theorem Vals.code2_wf {n₁ n₂ : USize} {x : Vals A n₁} {y : Vals A n₂}
    {r : USize × Enc × Enc × ((N : USize) × Vals A N × Enc)} (h : Vals.code2 x y = .ok r) (hx : Vals.WF x)
    (hy : Vals.WF y) : Vals.WF r.2.2.2.2.1 := by
  simp only [Vals.code2, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p hp
  have hn := catRows_ok hp
  split at h; · cases h
  rename_i sh hsh
  split at h; · cases h
  rename_i z hz
  okSplit
  cases h; exact Vals.concat_wf hn hz hx hy

namespace Tab


/-- A table `compSelM` answers is `compFrom`'s (`compFrom_wf`). -/
theorem compSelM_inl_wf {bits : Nat} {R : Tab A B} {S : Tab B C} {t : Tab A C}
    (h : compSelM bits R S = .ok (.inl t)) (hR : R.WF) (hS : S.WF) : t.WF := by
  simp only [Tab.compSelM, bind, Except.bind, pure, Except.pure] at h
  okSplit
  all_goals first | (cases h; exact compFrom_wf ‹_› hR hS) | cases h

/-- **`compSel` keeps `Tab.WF`**: `compFrom`'s table or the matrix read back (`ofBits_wf`). -/
theorem compSel_wf {bits : Nat} {R : Tab A B} {S : Tab B C} {t : Tab A C} (h : compSel bits R S = .ok t)
    (hR : R.WF) (hS : S.WF) : t.WF := by
  simp only [Tab.compSel, bind, Except.bind, pure, Except.pure] at h
  okSplit
  all_goals first | (cases h; exact compSelM_inl_wf ‹_› hR hS) | exact ofBits_wf h hR.1 hS.2

/-- **`keepBits` keeps `Tab.WF`**: rows of `T.canon` kept twice (`keep_wf`). -/
theorem keepBits_wf {T t : Tab A C} {n m : USize} {g w : USize} {o ra rc : Enc} {x : Vals A n} {y : Vals C m}
    (h : T.keepBits g w o x ra y rc = .ok t) (hT : T.WF) : t.WF := by
  simp only [Tab.keepBits, bind, Except.bind, pure, Except.pure] at h
  okSplit
  exact keep_wf h (keep_wf ‹_› (canon_wf ‹_› hT))

/-- **`ldivBits` keeps `Tab.WF`**: its matrix read back over the joined sides of `Vals.code2` (`code2_wf`). -/
theorem ldivBits_wf {R : Tab A B} {S : Tab A C} {UB : Tab B B} {UC : Tab C C} {t : Tab B C}
    (h : ldivBits R S UB UC = .ok t) (hR : R.WF) (hS : S.WF) (hB : UB.WF) (hC : UC.WF) : t.WF := by
  simp only [Tab.ldivBits, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨kb', kc', o', zbS, zcS⟩, h, hof⟩ := h
  simp only [Tab.ldivMat, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨ka, aR, aS, Za⟩, ha2, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨kb, bR, bU, Nb, zb, rb⟩, hb2, h⟩ := h; try dsimp only at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨kc, cS, cU, Nc, zc, rc⟩, hc2, h⟩ := h; try dsimp only at h
  split at h
  · cases h
  repeat (rw [Except.bind_eq_ok'] at h; obtain ⟨_, _, h⟩ := h; try dsimp only at h)
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  dsimp only at hof
  exact ofBits_wf hof (Vals.code2_wf hb2 hR.2 hB.2) (Vals.code2_wf hc2 hS.2 hC.2)





theorem ldiv_wf {R : Tab A B} {S : Tab A C} {UB : Tab B B} {UC : Tab C C} {t : Tab B C}
    (h : ldiv R S UB UC = .ok t) (hR : R.WF) (hS : S.WF) (hB : UB.WF) (hC : UC.WF) : t.WF := by
  simp only [Tab.ldiv, bind, Except.bind] at h
  split at h; · cases h
  rename_i r hr; split at h; · cases h
  rename_i s hs
  exact ldivOf_wf h (canon_wf hr hR) (canon_wf hs hS) hB hC

/-- **`ldivSel d` keeps `Tab.WF`** where its division `d` does at these arguments (`ldiv_wf`, `ldivOf_wf`), with
`ldivBits_wf`. -/
theorem ldivSel_wf {d : Tab A B → Tab A C → Tab B B → Tab C C → Except String (Tab B C)} {bits : Nat}
    {R : Tab A B} {S : Tab A C} {UB : Tab B B} {UC : Tab C C} {t : Tab B C}
    (hd : ∀ {t}, d R S UB UC = .ok t → t.WF) (h : ldivSel d bits R S UB UC = .ok t) (hR : R.WF) (hS : S.WF)
    (hB : UB.WF) (hC : UC.WF) : t.WF := by
  have hr := Tab.ldivRowsOk_of_ldivSel h
  simp only [Tab.ldivSel, if_pos hr, bind, Except.bind, pure, Except.pure] at h
  okSplit
  all_goals first | exact hd h | exact ldivBits_wf h hR hS hB hC

theorem rdiv_wf {R : Tab A C} {S : Tab B C} {UA : Tab A A} {UB : Tab B B} {t : Tab A B}
    (h : rdiv R S UA UB = .ok t) (hR : R.WF) (hS : S.WF) (hA : UA.WF) (hB : UB.WF) : t.WF := by
  simp only [Tab.rdiv, bind, Except.bind] at h
  okSplit
  exact conv_wf h (ldivOf_wf ‹_› (conv_wf ‹_› hS) (conv_wf ‹_› hR) hB hA)

/-- **`ldivTabMat`'s two sides keep `Vals.WF`**: each the joined side of a `Vals.code2` (`code2_wf`). -/
theorem ldivTabMat_sides_wf {R : Tab A B} {UB : Tab B B} {UC : Tab C C} {n m g w : USize} {o ra rc : Enc}
    {x : Vals A n} {y : Vals C m} {kb kc N N' : USize} {o' rb rc' : Enc} {zb : Vals B N} {zc : Vals C N'}
    (h : ldivTabMat R UB UC g w o x ra y rc = .ok (some (kb, kc, o', ⟨N, zb⟩, rb, ⟨N', zc⟩, rc')))
    (hR : R.WF) (hB : UB.WF) (hC : UC.WF) (hy : Vals.WF y) : Vals.WF zb ∧ Vals.WF zc := by
  simp only [Tab.ldivTabMat, bind, Except.bind, pure, Except.pure] at h
  okSplit
  cases h
  exact ⟨Vals.code2_wf ‹_› hR.2 hB.2, Vals.code2_wf ‹_› (Vals.gather_wf ‹_› hy) hC.2⟩

/-- **`compTabMat`'s key side keeps `Vals.WF`**: rows of `R.key` gathered. -/
theorem compTabMat_key_wf {R : Tab A B} {n g w ka M : USize} {o o' ra ra' : Enc} {x : Vals B n} {key : Vals A M}
    (h : compTabMat R g w o x ra = .ok (ka, o', ⟨M, key⟩, ra')) (hR : R.WF) : Vals.WF key := by
  simp only [Tab.compTabMat, bind, Except.bind, pure, Except.pure] at h
  okSplit
  cases h; exact Vals.gather_wf ‹_› hR.1

theorem inlConv_wf {n : USize} {X : Vals (.sum A B) n} {t : Tab (.sum A B) A} (h : Tab.inlConv X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  rcases hv : X.view with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩ <;> unfold Tab.inlConv at h <;> simp only [hv] at h
  · obtain ⟨rfl, rfl⟩ := Obj.band_some hb
    simp only [bind, Except.bind] at h
    okSplit
    exact comp_wf h (idU_wf ‹_› hX) (conv_wf ‹_› (inl_wf ‹_› trivial))
  have hXw := hX
  simp only [Vals.WF, ValsB.WFOn, hv] at hX
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i b hbm
  split at h; · cases h
  rename_i ws hws; obtain ⟨M, sel⟩ := ws
  split at h; · cases h
  rename_i G hG
  split at h; · cases h
  rename_i g hg
  split at h; · cases h
  rename_i u hu
  exact canon_wf h (selConv_holds (p := fun i => !tag.get i) (Arr.not_mask hbm) hws hG hg hu h hXw
    ((ValsB.WFOn_congr x fun i => by simp).1 hX.2.1)).1

theorem inrConv_wf {n : USize} {X : Vals (.sum A B) n} {t : Tab (.sum A B) B} (h : Tab.inrConv X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  rcases hv : X.view with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩ <;> unfold Tab.inrConv at h <;> simp only [hv] at h
  · -- a band column: both sides are gathers, whose `Vals.WF` is `Vals.gather_wf`'s, and a band side's is `True`
    unfold Tab.inrConvBand at h
    obtain ⟨rfl, rfl⟩ := Obj.band_some hb
    simp only [bind, Except.bind, pure, Except.pure, cast_eq, eq_mpr_eq_cast] at h
    -- UNBUILT: the splits are kscan, whereCol, ValsB.gather, Opt.gather, Arr.of; adjust to the goal state
    repeat (split at h; · cases h)
    cases h
    exact ⟨Vals.gather_wf ‹_› (by simp only [ValsB.WFOn, ValsB.view_ofOpt]; exact fun _ h => absurd trivial h), trivial⟩
  have hXw := hX
  simp only [Vals.WF, ValsB.WFOn, hv] at hX
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i ws hws; obtain ⟨M, sel⟩ := ws
  split at h; · cases h
  rename_i G hG
  split at h; · cases h
  rename_i g hg
  split at h; · cases h
  rename_i u hu
  exact canon_wf h (selConv_holds (p := fun i => tag.get i) (Arr.u1_mask tag) hws hG hg hu h hXw
    ((ValsB.WFOn_congr y fun i => by simp).1 hX.2.2)).1

/-! ### The power operators that build no cell -/

theorem length_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) .long} (h : Tab.length X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  obtain ⟨m, lo, hi, f⟩ := X
  simp only [Tab.length, bind, Except.bind] at h
  okSplit
  exact canon_wf h ⟨hX, trivial⟩

theorem atIx_wf {n : USize} {X : Vals (.prod (.arr B) .long) n} {t : Tab (.prod (.arr B) .long) B}
    (h : Tab.atIx X = .ok t) (hX : Vals.WF X) : t.WF := by
  obtain ⟨⟨m, lo, hi, f⟩, k⟩ := X
  simp only [Tab.atIx, bind, Except.bind] at h
  okSplit
  exact canon_wf h ⟨Vals.gather_wf ‹_› hX, Vals.gather_wf ‹_› hX.1.2.2.2⟩

/-- **The row `at` keeps `Tab.WF`**: `atIx` at the `i64` index, no table elsewhere. -/
theorem atRow_wf {N : Obj} {n : USize} {X : Vals (.prod (.arr B) N) n} {t : Tab (.prod (.arr B) N) B}
    (h : Tab.atRow X = .ok t) (hX : Vals.WF X) : t.WF := by
  cases N
  case atom a => cases a <;> first | exact atIx_wf h hX | simp [Tab.atRow] at h
  all_goals simp [Tab.atRow] at h

/-- **`asc` keeps `Tab.WF`**: the value side of a `canon` of `P.key`. -/
theorem asc_wf {P : Tab B B} {t : Tab .long B} (h : Tab.asc P = .ok t) (hP : P.WF) : t.WF := by
  simp only [Tab.asc, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i U hU; split at h; · cases h
  cases h; exact ⟨trivial, (canon_wf hU ⟨trivial, hP.1⟩).2⟩

/-- **`est` keeps `Tab.WF`** where the test `q` does: every table it builds is `mem X`, `pair`, `ran`, `−`, `≫` of
`Tab.WF` ones. -/
theorem est_wf {n : USize} {q : Tab (.prod B B) (.prod B B) → Except String (Tab (.prod B B) (.prod B B))}
    (hq : ∀ D t, q D = .ok t → D.WF → t.WF) {X : Vals (.arr B) n} {t : Tab (.arr B) B} (h : Tab.est q X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  simp only [Tab.est, bind, Except.bind] at h
  split at h; · cases h
  rename_i G hG; split at h; · cases h
  rename_i P hP; split at h; · cases h
  rename_i D hD; split at h; · cases h
  rename_i V hV; split at h; · cases h
  rename_i a ha; split at h; · cases h
  rename_i b hb; split at h; · cases h
  rename_i c hc; split at h; · cases h
  rename_i d hd; split at h; · cases h
  rename_i Y hY; split at h; · cases h
  rename_i e he; split at h; · cases h
  rename_i f hf
  have wG := mem_wf hG hX
  have wP := pair_wf hP wG wG
  have wD := ran_wf hD wP
  have wV := ran_wf hV wG
  have wY := diff_wf hY (diff_wf hb wD (hq _ _ ha wD)) (ran_wf hd (pair_wf hc wV wV))
  exact diff_wf h wG (comp_wf hf wP (outl_wf he wY.1))

end Tab

namespace Tab

/-- A property `W` that `pack` and every round of `step` keep holds of `fixOn`'s answer (`fixOn_inv`), whatever the
state: the table (`nu`, `mu`) or the table with its frontier (`star`). -/
theorem fixOn_wf {σ : Type} {size : σ → USize} {pack : σ → Except String σ} {out : String}
    {step : σ → Except String σ} (W : σ → Prop) (hp : ∀ X t, pack X = .ok t → W X → W t)
    (hs : ∀ X t, step X = .ok t → W X → W t) {k : Nat} {X t : σ} (h : fixOn size pack out step k X = .ok t)
    (hX : W X) : W t :=
  let ⟨_, _, wX, hY, hT, _⟩ := fixOn_inv W (fun _ _ _ wX hY hY' => hp _ _ hY' (hs _ _ hY wX)) k X t hX h
  hp _ _ hT (hs _ _ hY wX)

theorem mu_wf {what : String} {cap : Nat} {f : Tab A B → Except String (Tab A B)}
    (hf : ∀ X t, f X = .ok t → X.WF → t.WF) {t : Tab A B} (h : mu what cap f = .ok t) : t.WF := by
  simp only [mu, bind, Except.bind] at h
  split at h; · cases h
  refine fixOn_wf Tab.WF (fun _ _ => pack_wf) (fun X t hX wX => ?_) h (zero_wf ‹_›)
  simp only [bind, Except.bind] at hX
  split at hX; · cases hX
  exact union_wf hX wX (hf _ _ ‹_› wX)

theorem nu_wf {f : Tab A B → Except String (Tab A B)} {top : Tab A B}
    (hf : ∀ X t, f X = .ok t → X.WF → t.WF) {t : Tab A B} (h : nu f top = .ok t) (hT : top.WF) : t.WF := by
  simp only [nu, bind, Except.bind] at h
  split at h; · cases h
  refine fixOn_wf Tab.WF (fun _ _ => pack_wf) (fun X t hX wX => ?_) h (canon_wf ‹_› hT)
  simp only [bind, Except.bind] at hX
  split at hX; · cases hX
  exact inter_wf hX wX (hf _ _ ‹_› wX)

/-! ### `Λ`: `nil`, `lamOf`, `lam`, `E` -/

theorem nil_wf {n : USize} {D : Vals A n} {t : Tab A (.arr B)} (h : Tab.nil D = .ok t) (hD : Vals.WF D) :
    t.WF := by
  unfold Tab.nil at h; simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i z hz; split at h; · cases h
  refine canon_wf h ⟨hD, trivial, trivial, fun i _ => ?_, Vals.none_wf _ ‹_›⟩
  simp [ColB.get, Arr.zeros_get hz]

/-- **`lamOf` keeps `Tab.WF`**: `lamOf_canon`'s cells, clamped to the payload's rows. -/
theorem lamOf_wf {n : USize} {D : Vals A n} {r : Tab A B} {t : Tab A (.arr B)} (h : Tab.lamOf D r = .ok t)
    (hD : Vals.WF D) (hr : r.WF) : t.WF := by
  obtain ⟨U, hU, wU, -⟩ := lamOf_canon h hD hr
  exact canon_wf hU wU

theorem lam_wf {n : USize} {D : Vals A n} {R : Tab A B} {t : Tab A (.arr B)} (h : Tab.lam D R = .ok t)
    (hD : Vals.WF D) (hR : R.WF) : t.WF := by
  simp only [Tab.lam, bind, Except.bind] at h
  split at h; · cases h
  exact lamOf_wf h hD (canon_wf ‹_› hR)

theorem tau_wf {n : USize} {X : Vals A n} {t : Tab A (.arr A)} (h : Tab.tau X = .ok t) (hX : Vals.WF X) : t.WF := by
  simp only [Tab.tau, bind, Except.bind] at h
  split at h; · cases h
  exact lam_wf h hX (idU_wf ‹_› hX)

end Tab

/-! ### The list ops (`Rel/Run/List.lean`)

A new cell is laid out by `Vals.cells` over the EXPAND of its own widths (`Vals.cells_expand_wf`, each width bounded
by the payload sizes), or is a slice `[a, b)` of an input cell `[SN, EN)` with `SN ≤ a ≤ b ≤ EN ≤ m` (`cell_wf_nat`). -/
namespace Tab

theorem cat_wf {K : Obj} {P : Tab K (.prod (.arr B) (.arr B))} {t : Tab K (.arr B)} (h : Tab.cat P = .ok t)
    (hP : P.WF) : t.WF := by
  simp only [Tab.cat, bind, Except.bind] at h
  split at h; · cases h
  exact canon_wf h ⟨hP.1, Vals.cat_wf ‹_› hP.2.1 hP.2.2⟩

/-- **`snoc` keeps `Tab.WF`**: `cat` after `τ`, whose `n < 2^63` is `cat`'s guard (`Vals.cat_lt`). -/
theorem snoc_wf {K : Obj} {P : Tab K (.prod (.arr B) B)} {t : Tab K (.arr B)} (h : Tab.snoc P = .ok t)
    (hP : P.WF) : t.WF := by
  simp only [Tab.snoc, bind, Except.bind] at h
  split at h; · cases h
  rename_i y hy; split at h; · cases h
  rename_i z hz
  exact canon_wf h ⟨hP.1, Vals.cat_wf hz hP.2.1 (Vals.tau_wf hy (Vals.cat_lt hz) hP.2.2)⟩

theorem cons_wf {K : Obj} {P : Tab K (.prod B (.arr B))} {t : Tab K (.arr B)} (h : Tab.cons P = .ok t)
    (hP : P.WF) : t.WF := by
  simp only [Tab.cons, bind, Except.bind] at h
  split at h; · cases h
  rename_i y hy; split at h; · cases h
  rename_i z hz
  exact canon_wf h ⟨hP.1, Vals.cat_wf hz (Vals.tau_wf hy (Vals.cat_lt hz) hP.2.1) hP.2.2⟩

theorem zip_wf {K : Obj} {P : Tab K (.prod (.arr A) (.arr B))} {t : Tab K (.arr (.prod A B))}
    (h : Tab.zip P = .ok t) (hP : P.WF) : t.WF := by
  simp only [Tab.zip, bind, Except.bind] at h
  split at h; · cases h
  exact canon_wf h ⟨hP.1, Vals.zip_wf ‹_› hP.2.1 hP.2.2⟩

theorem prefix_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.arr B)} (h : Tab.«prefix» X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  simp only [Tab.«prefix», bind, Except.bind] at h
  split at h; · cases h
  rename_i u hu; split at h; · cases h
  have wu := uncat_wf hu hX
  exact comp_wf h wu (outl_wf ‹_› wu.2)

theorem suffix_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.arr B)} (h : Tab.suffix X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  simp only [Tab.suffix, bind, Except.bind] at h
  split at h; · cases h
  rename_i u hu; split at h; · cases h
  have wu := uncat_wf hu hX
  exact comp_wf h wu (outr_wf ‹_› wu.2)

theorem inits_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.arr (.arr B))} (h : Tab.inits X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  simp only [Tab.inits, bind, Except.bind] at h
  split at h; · cases h
  exact lamOf_wf h hX (prefix_wf ‹_› hX)

/-- **`tails` keeps `Tab.WF`**: `Λ(cat°)`'s cells kept, over the second column of their payload. -/
theorem tails_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.arr (.arr B))} (h : Tab.tails X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  simp only [Tab.tails, bind, Except.bind] at h
  split at h; · cases h
  rename_i U hU; split at h; · cases h
  rename_i L hL
  have wL := lamOf_wf hL hX (uncat_wf hU hX)
  obtain ⟨Ln, Lk, m, lo, hi, f⟩ := L
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  exact ⟨wL.1, wL.2.1, wL.2.2.1, wL.2.2.2.1, wL.2.2.2.2.2⟩

theorem sumOn_wf {u : QAtomicType} {n : USize} {X : Vals (.arr (.atom u)) n} {t : Tab (.arr (.atom u)) (.atom u)}
    (h : Tab.sumOn X = .ok t) (hX : Vals.WF X) : t.WF := by
  obtain ⟨m, lo, hi, f⟩ := X
  simp only [Tab.sumOn, bind, Except.bind] at h
  okSplit
  exact canon_wf h (keep_wf ‹_› ⟨hX, trivial⟩)

theorem sum_wf : {V : Obj} → {n : USize} → {X : Vals (.arr V) n} → {t : Tab (.arr V) V} → Tab.sum X = .ok t →
    Vals.WF X → t.WF
  | .atom _, _, _, _, h, hX => sumOn_wf h hX
  | .prod _ _, _, _, _, h, _ | .arr _, _, _, _, h, _ | .set _, _, _, _, h, _ | .nonEmpty _, _, _, _, h, _ | .sum _ _, _, _, _, h, _
  | .fix _, _, _, _, h, _ => by
    simp [Tab.sum, throw, throwThe, MonadExceptOf.throw] at h

theorem setify_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.arr B)} (h : Tab.setify X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  simp only [Tab.setify, bind, Except.bind] at h
  split at h; · cases h
  exact lamOf_wf h hX (mem_wf ‹_› hX)

/-- `unelems X` unfolded: `setify X` met with `idU X`, both `Tab.WF`, and every cell of the meet ascending (it is
`setify`'s, `lamDen_iff`). -/
theorem unelems_parts {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.set B)} (h : Tab.unelems X = .ok T)
    (hX : Vals.WF X) : ∃ S I u k m lo hi f, Tab.setify X = .ok S ∧ Tab.idU X = .ok I ∧ S.WF ∧ I.WF ∧
      S.inter I = .ok ⟨u, k, ⟨m, lo, hi, f⟩⟩ ∧ T = ⟨u, k, ⟨m, lo, hi, f⟩⟩ ∧
      ∀ i, (sliceRows lo hi i (ValsB.row f)).Pairwise B.lt := by
  simp only [Tab.unelems, bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨S, hS, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨I, hI, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨u, k, ⟨m, lo, hi, f⟩⟩, hU, h⟩ := h
  cases h
  have wS := setify_wf hS hX; have wI := idU_wf hI hX
  refine ⟨S, I, u, k, m, lo, hi, f, hS, hI, wS, wI, hU, rfl, fun i => ?_⟩
  obtain ⟨hs, -⟩ := (inter_holds hU wS wI _ _).1 ⟨i, rfl, rfl⟩
  exact ((Lang.lamDen_iff _ _ _).1 ((setify_den hS hX _ _).1 hs).2).1

/-- **`unelems X` keeps `Tab.WF`**: the meet's `.arr` clause, and its cells ascend (`unelems_parts`). -/
theorem unelems_wf {n : USize} {X : Vals (.arr B) n} {t : Tab (.arr B) (.set B)} (h : Tab.unelems X = .ok t)
    (hX : Vals.WF X) : t.WF := by
  obtain ⟨S, I, u, k, m, lo, hi, f, -, -, wS, wI, hU, rfl, hasc⟩ := unelems_parts h hX
  have wU := inter_wf hU wS wI
  exact ⟨wU.1, wU.2.1, wU.2.2.1, wU.2.2.2.1, wU.2.2.2.2, fun i _ => hasc i⟩

/-- **`unelems X` denotes `elemsDen°` on `X`** (`rowDens`): an array of `X` to the set it is, exactly where it
ascends (`setify` leaves it unchanged). -/
theorem unelems_holds {n : USize} {X : Vals (.arr B) n} {T : Tab (.arr B) (.set B)} (h : Tab.unelems X = .ok T)
    (hX : Vals.WF X) (l : List B.El) (s : (Obj.set B).El) : T.Holds l s ↔ (∃ i, X.row i = l) ∧ l = s.1 := by
  obtain ⟨S, I, u, k, m, lo, hi, f, hS, hI, wS, wI, hU, rfl, hasc⟩ := unelems_parts h hX
  have hr : ∀ i, (Obj.setRd B (sliceRows lo hi i (ValsB.row f))).1 = sliceRows lo hi i (ValsB.row f) := fun i => by
    unfold Obj.setRd; rw [dif_pos (hasc i)]; rfl
  constructor
  · rintro ⟨i, rfl, rfl⟩
    obtain ⟨hs, hi'⟩ := (inter_holds hU wS wI _ _).1 ⟨i, rfl, rfl⟩
    exact ⟨((setify_den hS hX _ _).1 hs).1, ((idU_holds hI hX _ _).1 hi').1.trans (hr i).symm⟩
  · rintro ⟨⟨j, hj⟩, rfl⟩
    have hs : S.Holds s.1 s.1 :=
      (setify_den hS hX _ _).2 ⟨⟨j, hj⟩, (Lang.lamDen_iff _ _ _).2 ⟨Obj.set_sorted s, fun _ => Iff.rfl⟩⟩
    obtain ⟨i, e1, e2⟩ := (inter_holds hU wS wI _ _).2 ⟨hs, (idU_holds hI hX _ _).2 ⟨rfl, j, hj⟩⟩
    exact ⟨i, e1, Subtype.ext ((hr i).trans e2)⟩

end Tab

end Rel
