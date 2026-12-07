module

public import Rel.RepCataDen
public import Rel.RepTabDiv
public import Rel.RepSetOps

@[expose] public section

/-! The function path of the level run (`Tab.cataFnStep`, architecture §8.7.1 step 3) at any number of `X` places: the
state holds one level keyed by node number, the children of a level are the next level's rows in order, so no join. -/

namespace Rel
open Rel.Lang Rel.Kernel Rel.Verify Enc Rel.Rep

/-- **One round of the function path** (`Tab.cataFnStep`): with `h` the table of `H` on its input (`hh`), the round of
level `l` (`a`, `c` its first sorted row and node count) answers one row per node `q < c` keyed `keyN q`, in order, whose
value is the image under `H` of the node's shape row `i` with its `X` places filled by the rows `sOf (a + q) + j` of `V`
(`sOf` the arity prefix sums within the level, `hso`). `hpl` bounds `rollF`'s words. The meaning holds under `M`, as
`hh`'s does: `M := False` is the `WF` part alone, for an `h` with no `H` it represents (`GenK.cata_wf`). -/
theorem Tab.cataFnStep_rep {F : PF Obj true} {n m : USize} {B : Obj} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : PF.Cols false F m} {L : Levels}
    {h : Tab (.atom .i64) (F.app fun _ => B) → Except String (Tab (.atom .i64) B)}
    {H : _root_.Rel (F.app fun _ => B).El B.El}
    {M : Prop} (hh : ∀ R T, R.WF → h R = .ok T → T.WF ∧ (M → ∀ k w, T.Holds k w ↔ ∃ r, R.Holds k r ∧ H r w))
    {l : Nat} {a c a' : USize} (hb : L.bounds l = .ok (a, c, a'))
    (haT : a.toNat + c.toNat ≤ L.T.toNat) (hc : c.toNat < 2 ^ 63) (hn : hasNul L.row = false)
    {sOf : Nat → Nat}
    (hso : ∀ q < c.toNat, sOf (a.toNat + q) = ((List.range q).map fun r => PF.arAt S (L.ri (a.toNat + r))).sum)
    (htot : ((List.range c.toNat).map fun r => PF.arAt S (L.ri (a.toNat + r))).sum < 2 ^ 63)
    (h64 : System.Platform.numBits = 64) (hSw : PF.WFOn S (fun _ => True))
    {V T : Tab (.atom .i64) B} (wV : V.WF) (hpl : F.places + V.n.toNat < 2 ^ 63)
    (hT : Tab.cataFnStep ⟨m, lo, up, d, S⟩ L h l V = .ok T) :
    T.WF ∧ T.n = c ∧ (∀ j : Fin T.n.toNat, ValsB.row T.key j = keyN j.1) ∧
    (M → ∀ q (hq : q < c.toNat) (i : Fin m.toNat), L.ri (a.toNat + q) = i.1 → ∀ w,
      (T.Holds (keyN q) w ↔ H (F.toEl (F.join (PF.row S i)
        (Vals.rowsAt V.val (sOf (a.toNat + q)) (F.Sh.2 (PF.row S i))) (Vals.rowsAt_length _ _ _))) w)) := by
  unfold Tab.cataFnStep at hT
  rw [hb] at hT
  simp only [bind, Except.bind_eq_ok'] at hT
  obtain ⟨abc, hbb, Sl, hSl, R, hR, p, hp, T0, hT0, hT⟩ := hT
  cases Except.ok.inj hbb
  by_cases hnc : T0.n ≠ c
  · simp [hnc, throw, throwThe, MonadExceptOf.throw, Except.bind] at hT
  simp only [ne_eq, Decidable.not_not] at hnc
  simp only [hnc, ne_eq, not_true_eq_false, ↓reduceIte, Except.bind_eq_ok'] at hT
  obtain ⟨p2, hp2, e, he, ⟨nb, o⟩, hw, hT⟩ := hT
  have hnb : nb = 0 := Decidable.byContradiction fun hne => by simp [hne, throw, throwThe, MonadExceptOf.throw] at hT
  simp only [hnb, ne_eq, not_true_eq_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hT
  subst hT
  -- the rows of the level: shape row `q` is the payload row `i`, its count the arity of `i`
  have hrow := fun q : Fin c.toNat => Tab.levelShapes_row hSl hc hn haT q
  have hcnt : ∀ q < c.toNat, PF.cntAt Sl q = PF.arAt S (L.ri (a.toNat + q)) := fun q hq => by
    obtain ⟨i, hi, hr⟩ := hrow ⟨q, hq⟩
    simp only [PF.cntAt, dif_pos hq, PF.arAt, Levels.ri, hi, dif_pos i.2, hr]
  have hsum : ∀ q ≤ c.toNat, ((List.range q).map (PF.cntAt Sl)).sum =
      ((List.range q).map fun r => PF.arAt S (L.ri (a.toNat + r))).sum := fun q hq =>
    congrArg List.sum (List.map_congr_left fun r hr => hcnt r (by have := List.mem_range.1 hr; omega))
  have hs : ((List.range c.toNat).map (PF.cntAt Sl)).sum < 2 ^ 63 := by rw [hsum _ (Nat.le_refl _)]; exact htot
  have wR := Tab.rollF_wf Sl V.val R hR wV.2 (Tab.levelShapes_wf hSl hSw) hs hpl h64
  have wR' : Tab.WF (⟨c, p, R⟩ : Tab (.atom .i64) (F.app fun _ => B)) :=
    ⟨by simp [Vals.WF, ValsB.WFOn, ColB.OwnedOn], wR⟩
  obtain ⟨wT, hTh⟩ := hh _ _ wR' hT0
  have hpk : ∀ q : Fin c.toNat, ValsB.row (o := false) (A := .atom .i64) p q = keyN q.1 := fun q => by
    rw [Vals.row_atom (t := .i64) p q, Arr.pos_get hp q]; rfl
  have hlt : ∀ {q r : Nat}, q < c.toNat → r < c.toNat → keyN q = keyN r → q = r := fun hq hr e =>
    keyN_inj (by omega) (by omega) e
  -- the keys: `whereCol` of the `.ne` words found no row, so key word `j` is position word `j`
  obtain ⟨-, -, -, hne⟩ := colMap_raw he
  have hb2 : ∀ i < c.toNat, (Enc.raw .i64 c e)[i]?.getD 0 < 2 := fun i hi => by
    have := hne i hi
    simp only [Op.eval, Op.w, Except.ok.injEq] at this
    rw [← this]; split <;> decide
  have hr : Enc.raw .i64 T0.n T0.key.enc = Enc.raw .i64 c T0.key.enc := congrArg (fun k => Enc.raw .i64 k T0.key.enc) hnc
  have hkey : ∀ j : Fin T0.n.toNat, ValsB.row T0.key j = keyN j.1 := fun j => by
    have hj : j.1 < c.toNat := hnc ▸ j.2
    have h0 : (Enc.raw .i64 c e)[j.1]?.getD 0 = 0 := Decidable.byContradiction fun hz => by
      obtain ⟨k, hk, -⟩ := (whereCol_mem hw hb2 j.1).2 ⟨hj, hz⟩
      rw [hnb] at hk; exact absurd hk (by simp)
    have := hne j.1 hj
    rw [h0] at this
    simp only [Op.eval, Op.w, Except.ok.injEq] at this
    have e' : (Enc.raw .i64 c T0.key.enc)[j.1]?.getD 0 = (Enc.raw .i64 c p2.enc)[j.1]?.getD 0 := by
      revert this; split <;> simp_all
    have hr2 : Enc.raw .i64 T0.n p2.enc = Enc.raw .i64 c p2.enc := congrArg (fun k => Enc.raw .i64 k p2.enc) hnc
    rw [Vals.row_atom (t := .i64) T0.key j, Arr.get_i64, hr, e', ← hr2, ← Arr.get_i64 p2 j, Arr.pos_get hp2]; rfl
  refine ⟨wT, hnc, hkey, fun hM q hq i hi w => ?_⟩
  have tr : ∀ {r r' : F.Sh.1} (s : Nat), r = r' →
      F.join r (Vals.rowsAt V.val s (F.Sh.2 r)) (Vals.rowsAt_length _ _ _) =
        F.join r' (Vals.rowsAt V.val s (F.Sh.2 r')) (Vals.rowsAt_length _ _ _) := by
    intro r r' s e; subst e; rfl
  obtain ⟨i', hi', hr⟩ := hrow ⟨q, hq⟩
  obtain rfl : i' = i := Fin.ext (hi'.symm.trans hi)
  have hRq := Tab.rollF_row Sl V.val R hR wV.2 hs h64 ⟨q, hq⟩
  have e1 : ((List.range q).map (PF.cntAt Sl)).sum = sOf (a.toNat + q) := by
    rw [hsum q (by omega), hso q hq]
  rw [e1, tr _ hr] at hRq
  rw [hTh hM]
  constructor
  · rintro ⟨r, ⟨j, hj, hrj⟩, hH⟩
    have hjq : j.1 = q := hlt j.2 hq (by rw [← hj, hpk j])
    obtain rfl : j = ⟨q, hq⟩ := Fin.ext hjq
    rwa [← hrj, hRq] at hH
  · intro hH
    exact ⟨_, ⟨⟨q, hq⟩, hpk _, rfl⟩, hRq ▸ hH⟩

/-- **The state of the function path at level `l`**: one `WF` row per node of the level (`L.start`), keyed by its number
`j` in order, whose value is the one `w` the level rounds `cataRel (levelStepDen S L H)` relate the sorted node
`start l + j` to, under `M` (`Tab.cataFnStep_rep`). Past the last level (`l = L.nlev`) it is the empty table. -/
def FnLevel {F : PF Obj true} {m : USize} {B : Obj} (S : PF.Cols false F m) (L : Levels)
    (H : _root_.Rel (F.app fun _ => B).El B.El) (M : Prop) (l : Nat) (V : Tab (.atom .i64) B) : Prop :=
  V.WF ∧ V.n.toNat = L.start (l + 1) - L.start l ∧ (∀ j : Fin V.n.toNat, ValsB.row V.key j = keyN j.1) ∧
    (M → ∀ (j : Fin V.n.toNat) w, ValsB.row V.val j = w ↔
      cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) (keyN (L.start l + j.1)) w)

/-- **`Tab.cataRounds` of `Tab.cataFnStep` holds the levels' fold, one level at a time** (the function path's analogue of
`Tab.cataRounds_levels`): from the state of level `N` (`FnLevel`; at `N = L.nlev` any empty table), `N` rounds give the
state of level `0`. Each level's arity sums come from `levels_side`/`levels_arity`, their bound from the next level's
block (`Tab.levels_trees_data`), the meaning from `LevelTrees` (`foldRel_alpha`). `hpl` is the word bound of `rollF`
over a whole level, which the caller checks once. -/
theorem Tab.cataFnRounds_levels {F : PF Obj true} {n m : USize} {B : Obj} {lo up : Arr .i64 n} {d : Arr .i64 m}
    {S : PF.Cols false F m} {L : Levels}
    {h : Tab (.atom .i64) (F.app fun _ => B) → Except String (Tab (.atom .i64) B)}
    {H : _root_.Rel (F.app fun _ => B).El B.El} {SN EN : Nat → Nat} {xs : List (Nat × Nat)}
    {M : Prop} (hh : ∀ R T, R.WF → h R = .ok T → T.WF ∧ (M → ∀ k w, T.Holds k w ↔ ∃ r, R.Holds k r ∧ H r w))
    (hSN : SN = cellWord lo) (hEN : EN = cellWord up)
    (hxs : xs = cellForest F.Sh.2 (PF.rowsImpl S) (Array.ofFn fun i : Fin m.toNat => (d.get i).toInt) n.toNat SN EN)
    (hn63 : n.toNat < 2 ^ 63) (hm63 : m.toNat < 2 ^ 63)
    (hwf : ValsB.WFOn (o := false) (A := .fix F) (n := n) ⟨m, lo, up, d, S⟩ fun _ => True)
    (hs : ((List.range n.toNat).map fun i => EN i - SN i).sum < 2 ^ 63)
    (hL : Tab.levels ⟨m, lo, up, d, S⟩ = .ok L)
    (h64 : System.Platform.numBits = 64) (hSw : PF.WFOn S (fun _ => True)) (hpl : F.places + L.T.toNat < 2 ^ 63) :
    ∀ N, N ≤ L.nlev → ∀ V res, Tab.cataRounds (Tab.cataFnStep ⟨m, lo, up, d, S⟩ L h) N V = .ok res →
      FnLevel S L H M N V → FnLevel S L H M 0 res := by
  obtain ⟨-, hlev, hri, hch⟩ := Tab.levels_trees_data hSN hEN hxs hn63 hm63 hwf hs hL
  obtain ⟨hn, -, -⟩ := levels_nul hL
  have har := levels_arity hSN hEN hxs hn63 hm63 hwf hs hL
  obtain ⟨Fs, hnl, hFsb, hside, hlevw⟩ := levels_side hSN hEN hxs hn63 hm63 hwf hs hL
  have hTlt : L.T.toNat < 2 ^ 63 := by
    obtain ⟨-, -, -, hT, -⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf hs hL
    rw [hT]; exact levels_xs_lt hSN hEN hxs hm63 hwf hs
  have hst : ∀ l, L.start l ≤ L.T.toNat := fun l => by
    unfold Levels.start
    split
    · rename_i a c a' hb; have := Levels.bounds_add hlev hb; omega
    · exact Nat.le_refl _
  -- every level starts at a later row than the one before (`dep Fs[l] = l`, `dep` monotone), so `nlev ≤ T`
  have hnlT : L.nlev ≤ L.T.toNat := by
    obtain ⟨g, Fs', hg, hT, hlo, hmono, hnl', hfw, hFs', hcov, hrw⟩ := levels_wf hSN hEN hxs hn63 hm63 hwf hs hL
    have hge : ∀ l (hl : l < Fs'.length), l ≤ Fs'[l] := by
      intro l
      induction l with
      | zero => intro _; exact Nat.zero_le _
      | succ l ihl =>
        intro hl
        have h1 := ihl (by omega)
        have hlt : Fs'[l] < Fs'[l + 1] := Nat.not_le.1 fun hle => by
          have := hmono _ _ hle (hFs' l (by omega)).1
          rw [(hFs' (l + 1) hl).2.1, (hFs' l (by omega)).2.1] at this; omega
        omega
    rw [hnl', hT]
    rcases Nat.eq_zero_or_pos Fs'.length with h0 | h0
    · omega
    · have := hge (Fs'.length - 1) (by omega); have := (hFs' (Fs'.length - 1) (by omega)).1; omega
  -- the fold `D` of the level rounds at a sorted node `k < T` is `foldRel H` of its tree
  have hD : ∀ k < L.T.toNat, ∃ Tr : Nat → (Obj.fix F).El, LevelTrees S L Tr ∧ ∀ k' < L.T.toNat, ∀ w,
      cataRel (levelStepDen S L H) L.nlev (fun _ _ => False) (keyN k') w ↔ foldRel H (Tr k') w := by
    intro k hk
    obtain ⟨hf, hex, -⟩ := Tab.cataRel_levels_trees (H := H) hSN hEN hxs hn63 hm63 hwf hs hL
    obtain ⟨Tr, hTr⟩ := hex (by omega)
    refine ⟨Tr, hTr, fun k' hk' w => ?_⟩
    rw [hf Tr hTr]
    exact ⟨fun ⟨k'', hk'', e, hf'⟩ => keyN_inj (by omega) (by omega) e ▸ hf', fun hf' => ⟨k', hk', rfl, hf'⟩⟩
  intro N
  induction N with
  | zero =>
    intro _ V res hr hV
    simp only [Tab.cataRounds, pure, Except.pure, Except.ok.injEq] at hr
    exact hr ▸ hV
  | succ N ih =>
    intro hN V res hr hV
    simp only [Tab.cataRounds, bind, Except.bind_eq_ok'] at hr
    obtain ⟨T, hT, T', hT', hr⟩ := hr
    have hNl : N < L.nlev := by omega
    obtain ⟨a, c, a', hb, hbd, hbT⟩ := hlev N hNl
    have hc : c.toNat < 2 ^ 63 := by omega
    let A : Nat → Nat := fun r => PF.arAt S (L.ri (a.toNat + r))
    -- the side word of node `a + q` is the arity sum of the nodes before it in the level, once that sum is a word
    have hFa : ∃ hN' : N < Fs.length, Fs[N] = a.toNat := by
      obtain ⟨a2, c2, a2', hb2, e, -⟩ := hFsb N (by omega)
      rw [hb] at hb2; cases hb2; exact ⟨by omega, e.symm⟩
    obtain ⟨hN', hFN⟩ := hFa
    have hsoW : ∀ q < c.toNat, ((List.range q).map A).sum < 2 ^ 63 → L.so (a.toNat + q) = ((List.range q).map A).sum := by
      intro q hq hlt
      obtain ⟨j, hj, hlw, hFj, hsw⟩ := hside (a.toNat + q) (by omega)
      have hlw' := hlevw N hN' (a.toNat + q) (by omega) (by
        obtain ⟨a2, c2, a2', hb2, -, e', -⟩ := hFsb N hN'
        rw [hb] at hb2; cases hb2; omega)
      have hjN : j = N := by
        rw [hlw] at hlw'
        have := congrArg UInt64.toNat hlw'
        have hU : UInt64.size = 2 ^ 64 := rfl
        rw [show j.toUInt64 = UInt64.ofNat j from rfl, show N.toUInt64 = UInt64.ofNat N from rfl,
          UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)] at this
        exact this
      subst hjN
      have e : ((List.range (a.toNat + q - Fs[j])).map fun i => ((raw .i64 L.T L.m)[Fs[j] + i]?.getD 0).toNat).sum =
          ((List.range q).map A).sum := by
        rw [hFN, show a.toNat + q - a.toNat = q by omega]
        refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
        have hr' := List.mem_range.1 hr
        obtain ⟨i, hi, hm, hlt'⟩ := har (a.toNat + r) (by omega)
        rw [hm, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have : UInt64.size = 2 ^ 64 := rfl; omega)]
        simp only [A, PF.arAt, Levels.ri, hi, dif_pos i.2]
      show ((raw .i64 L.T L.s)[a.toNat + q]?.getD 0).toNat = _
      rw [hsw, e, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; have : UInt64.size = 2 ^ 64 := rfl; omega)]
    -- the arity sums of the level stay inside the next level's block, so below `T`
    have hbound : ∀ q ≤ c.toNat, ((List.range q).map A).sum ≤ L.T.toNat := by
      intro q
      induction q with
      | zero => intro _; simp
      | succ q ihq =>
        intro hq
        have ih' := ihq (by omega)
        rw [List.range_succ, List.map_append, List.sum_append_nat]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        by_cases hA : A q = 0
        · omega
        have hk : a.toNat + q < L.T.toNat := by omega
        let i : Fin m.toNat := ⟨L.ri (a.toNat + q), hri _ hk⟩
        have hAi : A q = F.Sh.2 (PF.row S i) := by simp only [A, PF.arAt]; rw [dif_pos (hri _ hk)]
        obtain ⟨a2, c2, a2', hb2, -, hlt⟩ := hch N a c a' hb q (by omega) i rfl (A q - 1) (by omega)
        have := Levels.bounds_add hlev hb2
        rw [hsoW q (by omega) (by omega)] at hlt
        omega
    have hso : ∀ q < c.toNat, L.so (a.toNat + q) = ((List.range q).map A).sum := fun q hq =>
      hsoW q hq (by have := hbound q (by omega); omega)
    obtain ⟨wV, hVn, hVk, hVv⟩ := hV
    have hVT : V.n.toNat ≤ L.T.toNat := by have := hst (N + 1 + 1); omega
    obtain ⟨wT, hTn, hkey, hval⟩ := Tab.cataFnStep_rep hh hb (by omega) hc hn (sOf := L.so) hso
      (Nat.lt_of_le_of_lt (hbound _ (Nat.le_refl _)) hTlt) h64 hSw wV (by omega) hT
    obtain ⟨hn', hl'⟩ := Tab.pack_toList hT' wT
    have wT' := Tab.pack_wf hT' wT
    have hsN : L.start N = a.toNat := Levels.start_eq hb
    have hsN1 : L.start (N + 1) = a'.toNat := Levels.start_succ hlev hb
    -- the rows of `T'` are those of `T` (`pack` keeps them in order)
    have hrow' : ∀ j : Fin T'.n.toNat, ValsB.row T'.key j = ValsB.row T.key ⟨j.1, hn' ▸ j.2⟩ ∧
        ValsB.row T'.val j = ValsB.row T.val ⟨j.1, hn' ▸ j.2⟩ := fun j => by
      have e : T'.toList[j.1]'(by simp [Tab.toList]) =
          T.toList[j.1]'(by simp only [Tab.toList, List.length_ofFn]; have := j.2; have : T'.n.toNat = T.n.toNat := by rw [hn']
                            omega) := by
        simp only [hl']
      simp only [Tab.toList, List.getElem_ofFn] at e
      exact Prod.mk.inj e
    refine ih (by omega) T' res hr ⟨wT', by rw [hn', hTn, hsN1, hsN]; omega, fun j => by
      rw [(hrow' j).1, hkey], fun hM j w => ?_⟩
    rw [(hrow' j).2, hsN]
    have hTc : T.n.toNat = c.toNat := by rw [hTn]
    have hj : j.1 < c.toNat := by have := j.2; have : T'.n.toNat = T.n.toNat := by rw [hn']
                                  omega
    have hk : a.toNat + j.1 < L.T.toNat := by omega
    let i : Fin m.toNat := ⟨L.ri (a.toNat + j.1), hri _ hk⟩
    obtain ⟨Tr, hTr, hDTr⟩ := hD _ hk
    rw [hDTr _ hk]
    -- the value of row `j` is the one image of `T`'s key `j`
    have hval' : ValsB.row T.val ⟨j.1, hn' ▸ j.2⟩ = w ↔ T.Holds (keyN j.1) w := by
      constructor
      · rintro rfl; exact ⟨_, hkey _, rfl⟩
      · rintro ⟨j', hj', rfl⟩
        rw [hkey] at hj'
        have := keyN_inj (by have := j'.2; omega) (by omega) hj'
        exact congrArg _ (Fin.ext this.symm)
    rw [hval', hval hM j.1 hj i rfl]
    obtain ⟨hchk, hTq⟩ := hTr N a c a' hb j.1 hj i rfl
    obtain ⟨ts, hts, hts'⟩ := exists_children (F.Sh.2 (PF.row S i)) fun k => Tr (a'.toNat + L.so (a.toNat + j.1) + k)
    rw [hTq ts hts hts', foldRel_alpha]
    -- the children: `foldRel H` of child `k` is row `so + k` of `V`, the state of level `N + 1`
    have hkid : ∀ k (hk : k < ts.length), ∃ hv : L.so (a.toNat + j.1) + k < V.n.toNat, ∀ x,
        foldRel H ts[k] x ↔ ValsB.row V.val ⟨_, hv⟩ = x := by
      intro k hk
      obtain ⟨a2, c2, a2', hb2, ha2, hlt⟩ := hch N a c a' hb j.1 hj i rfl k (hts ▸ hk)
      have hbd2 := Levels.bounds_add hlev hb2
      have hs2 : L.start (N + 1 + 1) = a2'.toNat := Levels.start_succ hlev hb2
      have hv : L.so (a.toNat + j.1) + k < V.n.toNat := by rw [hVn, hs2, hsN1]; omega
      refine ⟨hv, fun x => ?_⟩
      rw [hts' k hk, ← hDTr _ (by have := hchk k (hts ▸ hk); omega), hVv hM ⟨_, hv⟩ x, hsN1, Nat.add_assoc]
    constructor
    · intro hH
      refine ⟨_, (PF.mapDen_join F _ _ _ _ _).2 ⟨_, Vals.rowsAt_length _ _ _, rfl,
        List.forall₂_of_length_eq_of_get (by rw [hts, Vals.rowsAt_length]) fun k hk _ => ?_⟩, hH⟩
      obtain ⟨hv, hx⟩ := hkid k hk
      refine (hx _).2 ?_
      simp only [List.get_eq_getElem, Vals.rowsAt, List.getElem_map, List.getElem_range, dif_pos hv]
    · rintro ⟨y, hm, hH⟩
      obtain ⟨ds, hd, rfl, hall⟩ := (PF.mapDen_join F _ _ _ _ _).1 hm
      have e : ds = Vals.rowsAt V.val (L.so (a.toNat + j.1)) (F.Sh.2 (PF.row S i)) := by
        apply List.ext_getElem (by rw [hd, Vals.rowsAt_length])
        intro k h1 _
        have hk : k < ts.length := by omega
        obtain ⟨hv, hx⟩ := hkid k hk
        have := (hx _).1 (by simpa only [List.get_eq_getElem] using hall.get hk h1)
        simp only [Vals.rowsAt, List.getElem_map, List.getElem_range, dif_pos hv]
        exact this.symm
      subst e
      exact hH

end Rel
