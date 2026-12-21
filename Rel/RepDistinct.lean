module


public import Rel.RepAsc







public import Rel.Lang.Laws.Elems
public import Rel.RepSums




-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The law of `Tab.distinct` (`Rel/Run/Distinct.lean`): both branches denote `distinctDen`, the meaning of
`firstOcc(x) x`. The text branch by the laws of its operators; the runs branch because, the keys being the positions
and the values in runs, `kseen`'s first rows (`firstsOf`) are the least positions of each value, ascending. -/

namespace Rel
open Rel.Kernel Rel.Verify Rel.Rep

namespace Tab

/-- **`agg(x°, at(0))`'s range is the least positions**: `p` heads the ascending list of a value's positions iff
no position of that value is below it. -/
theorem head_firsts {B : Obj} {T : Obj.El .long → B.El → Prop} {b : B.El} {ys : List (Obj.El .long)}
    (hs : ys.Pairwise (Obj.lt .long)) (hm : ∀ q, q ∈ ys ↔ T q b) (p : Obj.El .long) :
    (∃ h : 0 < ys.length, p = ys[0]'h) ↔ T p b ∧ ∀ q, T q b → ¬ Obj.lt .long q p := by
  cases ys with
  | nil => simp only [List.length_nil, Nat.lt_irrefl, IsEmpty.exists_iff, false_iff, not_and]
           exact fun h => absurd ((hm p).2 h) (by simp)
  | cons y ys =>
    rw [List.pairwise_cons] at hs
    simp only [List.length_cons, Nat.zero_lt_succ, List.getElem_cons_zero, exists_const]
    constructor
    · rintro rfl
      refine ⟨(hm p).1 List.mem_cons_self, fun q hq hlt => ?_⟩
      rcases List.mem_cons.1 ((hm q).2 hq) with rfl | hq'
      · exact Obj.lt_irrefl _ _ hlt
      · exact Obj.lt_asymm _ (hs.1 q hq') hlt
    · rintro ⟨hp, hmin⟩
      rcases List.mem_cons.1 ((hm p).2 hp) with rfl | hp'
      · rfl
      · exact absurd (hs.1 p hp') (hmin y ((hm y).1 List.mem_cons_self))

/-- **A run's rows are an interval**: where equal keys sit in one run (`hrun`), row `i` has the key of the `r`-th first row
`F[r]` exactly when it lies from `F[r]` up to the next first row (or `m`). -/
theorem runs_interval {α : Type} [DecidableEq α] {g : Nat → α} {m : Nat}
    (hrun : ∀ a b c, a ≤ b → b ≤ c → c < m → g a = g c → g b = g a)
    {r : Nat} (hr : r < (firstsOf g m).length) {i : Nat} (hi : i < m) :
    g i = g (firstsOf g m)[r] ↔ (firstsOf g m)[r] ≤ i ∧ i < ((firstsOf g m)[r + 1]?.getD m) := by
  obtain ⟨hsort, hmem, -, -, -, hgrp⟩ := firsts_spec g m
  have hgi := hgrp i hi
  generalize groupOf g m i = r' at hgi
  generalize firstsOf g m = F at *
  have hlt : ∀ a b (ha : a < F.length) (hb : b < F.length), a < b → F[a] < F[b] :=
    fun a b ha hb hab => List.pairwise_iff_getElem.1 hsort a b ha hb hab
  have hFr := (hmem _).1 (List.getElem_mem hr)
  constructor
  · intro e
    refine ⟨Nat.le_of_not_lt fun h => hFr.2 i h e, ?_⟩
    cases h1 : F[r + 1]? with
    | none => simpa using hi
    | some q =>
      obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      simp only [Option.getD_some]
      refine Nat.lt_of_not_le fun hle => ?_
      have hq1 := (hmem _).1 (List.getElem_mem hq)
      have hlt' := hlt r (r + 1) hr hq (Nat.lt_succ_self r)
      exact hq1.2 F[r] hlt' (hrun F[r] F[r + 1] i hlt'.le hle hi e.symm).symm
  · rintro ⟨h1, h2⟩
    obtain ⟨hj, hle, hge, -⟩ := hgi
    rcases Nat.lt_trichotomy r' r with h | h | h
    · exfalso
      have hl := hlt r' r hj hr h
      exact hFr.2 F[r'] hl (hrun F[r'] F[r] i hl.le h1 hi hge).symm
    · subst h; exact hge.symm
    · exfalso
      have hr1 : r + 1 < F.length := by omega
      have : F[r + 1] ≤ F[r'] := by
        rcases Nat.lt_or_eq_of_le (show r + 1 ≤ r' by omega) with h' | h'
        · exact (hlt _ _ hr1 hj h').le
        · subst h'; exact Nat.le_refl _
      rw [List.getElem?_eq_getElem hr1, Option.getD_some] at h2
      omega

/-- **`distinctText x` denotes `distinctDen`**: each operator's law in turn (`lam_den`, `atRow_den`, `comp_holds`,
`ran_holds`, `asc_holds`, `dom_holds`); `at(0)` of `Λ(x°)` is the least position (`head_firsts`), whose list
exists as `x` has finitely many keys (`lamDen_total`). -/
theorem distinctText_holds {B : Obj} {x t : Tab .long B} (h : x.distinctText = .ok t) (wx : x.WF)
    (j : Obj.El .long) (b : B.El) : t.Holds j b ↔ distinctDen x.Holds j b := by
  unfold distinctText at h
  simp only [bind, conv, pure] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨L, hL, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨H, hH, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨G, hG, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨F, hF, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨S, hS, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨D, hD, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨P, hP, h⟩ := h
  cases hc
  have wc : Tab.WF (⟨x.n, x.val, x.key⟩ : Tab B .long) := ⟨wx.2, wx.1⟩
  have hcH : ∀ b p, Tab.Holds (⟨x.n, x.val, x.key⟩ : Tab B .long) b p ↔ x.Holds p b :=
    fun _ _ => ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩
  have wL := lam_wf hL wc.1 wc
  have hX : Vals.WF (A := .prod (.arr .long) .long) (n := L.n) (L.val, z) := ⟨wL.2, trivial⟩
  have wH := atRow_wf hH hX
  have w1 : Tab.WF (⟨L.n, L.key, (L.val, z)⟩ : Tab B (.prod (.arr .long) .long)) := ⟨wL.1, hX⟩
  have wG := comp_wf hG w1 wH
  have wF := ran_wf hF wG
  have wD := dom_wf hD wx
  have wS := asc_wf hS wF
  -- `G`: a value `b` to its least position
  have hGH : ∀ b p, G.Holds b p ↔ x.Holds p b ∧ ∀ q, x.Holds q b → ¬ Obj.lt .long q p := fun b p => by
    rw [comp_holds hG w1 wH]
    constructor
    · rintro ⟨m, ⟨i, hk, rfl⟩, hm⟩
      obtain ⟨-, ha⟩ := (atRow_den hH hX _ p).1 hm
      obtain ⟨-, ha⟩ := (Lang.atOn_iff _ _).1 ha
      have hLi : L.Holds b (L.val.row i) := ⟨i, hk, rfl⟩
      obtain ⟨hs, hm'⟩ := (Lang.lamDen_iff _ _ _).1 ((lam_den hL wc.1 wc b _).1 hLi).2
      have hz0 : ValsB.row (o := false) (A := .long) z i = 0 := by rw [Vals.row_atom, Arr.zeros_get hz]
      change Lang.atDen (ValsB.row (o := false) (A := .long) z i).toInt.toNat (L.val.row i) p at ha
      rw [hz0, Lang.atDen_iff] at ha
      exact (head_firsts hs (fun q => (hm' q).trans (hcH b q)) p).1 ha
    · intro hp
      obtain ⟨ys, hys⟩ := Lang.lamDen_total (Tab.Holds (⟨x.n, x.val, x.key⟩ : Tab B .long)) b
        (List.ofFn fun i => x.key.row i) (fun q hq => by
          obtain ⟨i, h1, -⟩ := (hcH b q).1 hq; exact List.mem_ofFn.2 ⟨i, h1⟩)
        (fun q r _ _ e => Obj.key_inj _ q r e)
      obtain ⟨i0, -, hi0⟩ := hp.1
      obtain ⟨i, hk, hv⟩ := (lam_den hL wc.1 wc b ys).2 ⟨⟨i0, hi0⟩, hys⟩
      obtain ⟨hs, hm'⟩ := (Lang.lamDen_iff _ _ _).1 hys
      refine ⟨(L.val.row i, ValsB.row (o := false) (A := .long) z i), ⟨i, hk, rfl⟩, ?_⟩
      refine (atRow_den hH hX _ p).2 ⟨⟨i, rfl⟩, (Lang.atOn_iff _ _).2 ?_⟩
      have hz0 : ValsB.row (o := false) (A := .long) z i = 0 := by rw [Vals.row_atom, Arr.zeros_get hz]
      refine ⟨by show (0 : Int) ≤ (ValsB.row (o := false) (A := .long) z i).toInt; rw [hz0]; simp, ?_⟩
      change Lang.atDen (ValsB.row (o := false) (A := .long) z i).toInt.toNat (L.val.row i) p
      rw [hz0, Lang.atDen_iff, hv]
      exact (head_firsts hs (fun q => (hm' q).trans (hcH b q)) p).2 hp
  have hfirst : (fun p => ∃ c, F.Holds p c) = firstsDen x.Holds := by
    funext p; apply propext
    refine ⟨fun ⟨_, hp⟩ => ?_, fun ⟨b, hb⟩ => ⟨p, (ran_holds hF wG.2 p p).2 ⟨rfl, b, (hGH b p).2 hb⟩⟩⟩
    obtain ⟨rfl, b, hb⟩ := (ran_holds hF wG.2 _ _).1 hp
    exact ⟨b, (hGH b _).1 hb⟩
  have hS' := asc_holds hS wF
  rw [hfirst] at hS'
  rw [comp_holds h (comp_wf hP wD wS) wx]
  unfold distinctDen
  constructor
  · rintro ⟨p, hjp, hpb⟩
    obtain ⟨j', hD', hS''⟩ := (comp_holds hP wD wS j p).1 hjp
    obtain ⟨rfl, hj⟩ := (dom_holds hD wx.1 _ _).1 hD'
    exact ⟨hj, p, (congrFun (congrFun hS' _) p).mp hS'', hpb⟩
  · rintro ⟨hj, p, ha, hpb⟩
    exact ⟨p, (comp_holds hP wD wS j p).2 ⟨j, (dom_holds hD wx.1 _ _).2 ⟨rfl, hj⟩,
      (congrFun (congrFun hS' _) p).mpr ha⟩, hpb⟩

/-- **`keysArePos` answering `true` means the keys are the positions**: `colMap .ne` marks a row `1` where its key is
not its position, `colPrefixN .add`'s count is the sum of the marks (`colPrefix_add_sum`, `colPrefixN_eq`), so a
count `0` leaves no row marked. -/
theorem keysArePos_pos {B : Obj} {x : Tab .long B} (h : x.keysArePos = .ok true) (hn : x.n.toNat < 2 ^ 63)
    (i : Fin x.n.toNat) : (x.key.row i).toInt = i.1 := by
  unfold keysArePos at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i d hd
  split at h; · cases h
  rename_i pc hpc
  obtain ⟨P, c⟩ := pc
  have hc : c = 0 := by simpa using h
  subst hc
  obtain ⟨-, -, -, hr⟩ := colMap_raw hd
  let wN : Nat → Nat := fun G => if (Enc.raw .i64 x.n (Arr.enc (t := .i64) x.key))[G]?.getD 0 = G.toUInt64 then 0 else 1
  have hw : ∀ G < x.n.toNat, (Enc.raw .i64 x.n d)[G]?.getD 0 = (wN G).toUInt64 := fun G hG => by
    have e := hr G hG
    rw [raw_pos_word hG] at e
    simp only [Op.eval, Except.ok.injEq] at e
    rw [← e]; simp only [wN, Op.w]; split <;> simp_all
  have hs := colPrefix_add_sum (colPrefixN_prefix hpc) wN hw
  have hw1 : ∀ G, wN G ≤ 1 := fun G => by simp only [wN]; split <;> omega
  have hle : ∀ m, ((List.range m).map wN).sum ≤ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have := hw1 m; omega
  have h0 := colPrefixN_eq hpc (x := ((List.range x.n.toNat).map wN).sum)
    (hx := by have := hle x.n.toNat; omega)
    (hl := fun hp => by have := hs (x.n.toNat - 1) (by omega); rwa [Nat.sub_add_cancel hp] at this)
    (h0 := fun hz => by rw [hz]; rfl)
  have hi := (List.sum_eq_zero_iff_forall_eq_nat.1 h0.symm) (wN i.1) (List.mem_map.2 ⟨i.1, List.mem_range.2 i.2, rfl⟩)
  have e : (Enc.raw .i64 x.n (Arr.enc (t := .i64) x.key))[i.1]?.getD 0 = i.1.toUInt64 := by
    by_contra hne; simp [wN, hne] at hi
  show (ValsB.row (o := false) (A := .long) x.key i).toInt = i.1
  rw [Vals.row_atom (t := .i64), Arr.get_i64]
  change ((Enc.raw .i64 x.n (Arr.enc (t := .i64) x.key))[i.1]?.getD 0).toInt64.toInt = i.1
  rw [e]
  exact Int64.toInt_ofNat_of_lt (by omega)

/-- **What `runsOf` answering means**: the frame is short, its keys passed `keysArePos`, and `kseen` answered on its
values with `k` groups whose first rows are `f`. -/
theorem runsOf_ok {B : Obj} {x : Tab .long B} {k : Nat} {f : Enc} (h : x.runsOf = .ok (some (k, f))) :
    x.n.toNat < 2 ^ 63 ∧ x.keysArePos = .ok true ∧
      ∃ es g, ValsB.cols x.val = .ok es ∧ kseen x.n es = .ok (k, g, f) := by
  have hn : x.n.toNat < 2 ^ 63 := by
    by_contra hn
    simp only [runsOf, show 2 ^ 63 ≤ x.n.toNat by omega, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      reduceCtorEq] at h
  simp only [runsOf, show ¬ 2 ^ 63 ≤ x.n.toNat by omega, ↓reduceIte] at h
  refine ⟨hn, ?_⟩
  cases hk : x.keysArePos with
  | error e => simp [hk, bind, Except.bind] at h
  | ok v =>
  cases v
  · simp [hk, bind, Except.bind, pure, Except.pure] at h
  cases hes : ValsB.cols x.val with
  | error e => simp [hk, hes, bind, Except.bind] at h
  | ok es =>
  cases hks : kseen x.n es with
  | error e => simp [hk, hes, hks, bind, Except.bind, pure, Except.pure] at h
  | ok r =>
  obtain ⟨k', g, f'⟩ := r
  simp [hk, hes, hks, bind, Except.bind, pure, Except.pure] at h
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  exact ⟨by first | rfl | exact hk, es, g, by first | rfl | exact hes, by first | exact hks | rfl⟩

/-- **`distinctRuns x` denotes `distinctDen`** where it answers: the keys are the positions (`keysArePos_pos`), so
`firstsDen x` is the positions in `kseen`'s firsts `F` (`firsts_spec`: no earlier row of equal code, and equal codes
are equal values, `Vals.seenKey_iff_row`), `F` ascends, so `asc` numbers them `0 … k-1` (`lt_sorted_unique`), and
row `r` of the answer is `x`'s value at `F[r]` (`ValsB.gather_row`). -/
theorem distinctRuns_holds {B : Obj} {x t : Tab .long B} (h : x.distinctRuns = .ok (some t)) (wx : x.WF)
    (j : Obj.El .long) (b : B.El) : t.Holds j b ↔ distinctDen x.Holds j b := by
  simp only [distinctRuns, bind, Except.bind] at h
  cases hr : x.runsOf with
  | error e => simp [hr] at h
  | ok o =>
  rcases o with _ | ⟨k, f⟩
  · simp [hr, pure, Except.pure] at h
  obtain ⟨hn, hk, es, g, hes, hks⟩ := runsOf_ok hr
  cases hP : Arr.pos k.toUSize with
  | error e => simp [hr, hP] at h
  | ok P =>
  cases hy : ValsB.gather k.toUSize f x.val with
  | error e => simp [hr, hP, hy] at h
  | ok y =>
  simp only [hr, hP, hy, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
  subst h
  -- the firsts `F` of the codes and what they are
  obtain ⟨hkF, -, hf⟩ := kseen_ok hks
  obtain ⟨hsort, hmem, -⟩ := firsts_spec (seenKey x.n es) x.n.toNat
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := x.n.toNat_lt_size
  have hkn : k ≤ x.n.toNat := by
    rw [hkF]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hkU : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
  have hrf : Enc.raw .i64 k.toUSize f = ((firstsOf (seenKey x.n es) x.n.toNat).map Nat.toUInt64).toArray := by
    rw [hf]; exact (wordsFoR_closed _ (by rw [hkU, hkF]; simp)).2.1
  have hnub : Vals.nub x.val = .ok ⟨k.toUSize, y⟩ := by
    simp only [Vals.nub, show ¬ 2 ^ 63 ≤ x.n.toNat by omega, ↓reduceIte, hes, hks, hy, bind, Except.bind,
      Functor.map, Except.map]
  have hK := Vals.seenKey_iff_row hnub wx.2 hes
  -- the keys are the positions, as `Int64.ofNat`
  have hof : ∀ a < 2 ^ 63, (Int64.ofNat a).toInt = a := fun a h => Int64.toInt_ofNat_of_lt h
  have hkey : ∀ i : Fin x.n.toNat, x.key.row i = Int64.ofNat i.1 := fun i =>
    Int64.toInt_inj.1 (by rw [keysArePos_pos hk hn i, hof _ (by omega)])
  have hinj : ∀ a c, a < 2 ^ 63 → c < 2 ^ 63 → Int64.ofNat a = Int64.ofNat c → a = c := fun a c ha hc e => by
    have := congrArg Int64.toInt e; rw [hof a ha, hof c hc] at this; exact_mod_cast this
  have hlt : ∀ a c, a < 2 ^ 63 → c < 2 ^ 63 → (Obj.lt .long (Int64.ofNat a) (Int64.ofNat c) ↔ a < c) :=
    fun a c ha hc => by rw [Obj.lt_atom, Int64.lt_iff_toInt_lt, hof a ha, hof c hc]; omega
  have hX : ∀ p b, x.Holds p b ↔ ∃ i : Fin x.n.toNat, p = Int64.ofNat i.1 ∧ x.val.row i = b := fun p b =>
    ⟨fun ⟨i, h1, h2⟩ => ⟨i, h1 ▸ hkey i, h2⟩, fun ⟨i, h1, h2⟩ => ⟨i, h1 ▸ hkey i, h2⟩⟩
  -- `firstsDen x` is the positions in `F`
  have hfd : ∀ p, firstsDen x.Holds p ↔ ∃ i ∈ firstsOf (seenKey x.n es) x.n.toNat, Int64.ofNat i = p := fun p => by
    constructor
    · rintro ⟨b, hpb, hmin⟩
      obtain ⟨i, rfl, hb⟩ := (hX _ _).1 hpb
      refine ⟨i.1, (hmem i.1).2 ⟨i.2, fun q hq e => hmin (Int64.ofNat q)
        ((hX _ _).2 ⟨⟨q, by omega⟩, rfl, ((hK ⟨q, by omega⟩ i).1 e).trans hb⟩) ((hlt q i.1 (by omega) (by omega)).2 hq)⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hin := (hmem i).1 hi
      refine ⟨x.val.row ⟨i, hin.1⟩, (hX _ _).2 ⟨⟨i, hin.1⟩, rfl, rfl⟩, fun q hq hl => ?_⟩
      obtain ⟨q', rfl, hq'⟩ := (hX _ _).1 hq
      exact hin.2 q'.1 ((hlt q'.1 i (by omega) (by omega)).1 hl) ((hK q' ⟨i, hin.1⟩).2 hq')
  -- so `asc` numbers the positions of `F` in order
  let ys0 := (firstsOf (seenKey x.n es) x.n.toNat).map Int64.ofNat
  have hlen : ∀ i ∈ firstsOf (seenKey x.n es) x.n.toNat, i < 2 ^ 63 := fun i hi => by
    have := firsts_lt _ _ hi; omega
  have hs0 : ys0.Pairwise (Obj.lt .long) := List.pairwise_map.2 (hsort.imp_of_mem fun ha hc hac =>
    (hlt _ _ (hlen _ ha) (hlen _ hc)).2 hac)
  have hm0 : ∀ p, p ∈ ys0 ↔ firstsDen x.Holds p := fun p => by rw [hfd]; simp [ys0]
  have hasc : ∀ j p, ascDen .long (firstsDen x.Holds) j p ↔ ∃ r, ys0[r]? = some p ∧ j = Int64.ofNat r :=
    fun j p => ⟨fun ⟨ys, hs, hm, r, h1, h2⟩ => by
      rw [lt_sorted_unique hs hs0 (fun b => (hm b).trans (hm0 b).symm)] at h1; exact ⟨r, h1, h2⟩,
      fun ⟨r, h1, h2⟩ => ⟨ys0, hs0, hm0, r, h1, h2⟩⟩
  -- the answer's row `r`: position `r`, and `x`'s value at `F[r]`
  have hPr : ∀ r : Fin k.toUSize.toNat, ValsB.row (o := false) (A := .long) P r = Int64.ofNat r.1 := fun r =>
    Int64.toInt_inj.1 (by rw [Arr.pos_row_toInt hP (by omega) r, hof _ (by omega)])
  have hrow : ∀ r : Fin k.toUSize.toNat, ∃ i : Fin x.n.toNat,
      (firstsOf (seenKey x.n es) x.n.toNat)[r.1]? = some i.1 ∧ ValsB.row y r = x.val.row i := fun r => by
    obtain ⟨i, e, hr⟩ := ValsB.gather_row x.val hy r
    refine ⟨i, ?_, hr⟩
    have hrl : r.1 < (firstsOf (seenKey x.n es) x.n.toNat).length := by have := r.2; omega
    have hq := firsts_lt _ _ (List.getElem_mem hrl)
    rw [hrf] at e
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hrl, Option.map_some,
      Option.getD_some] at e
    rw [List.getElem?_eq_getElem hrl, ← e]; congr 1; simp; omega
  show (∃ r, ValsB.row (o := false) (A := .long) P r = j ∧ ValsB.row y r = b) ↔ _
  unfold distinctDen
  constructor
  · rintro ⟨r, hj, hb⟩
    obtain ⟨i, hi, hyr⟩ := hrow r
    rw [hPr] at hj; subst hj
    exact ⟨⟨x.val.row ⟨r.1, by omega⟩, (hX _ _).2 ⟨⟨r.1, by omega⟩, rfl, rfl⟩⟩, Int64.ofNat i.1,
      (hasc _ _).2 ⟨r.1, by simp [ys0, hi], rfl⟩, (hX _ _).2 ⟨i, rfl, hyr.symm.trans hb⟩⟩
  · rintro ⟨-, p, ha, hpb⟩
    obtain ⟨r, h1, rfl⟩ := (hasc _ _).1 ha
    obtain ⟨i, rfl, hb⟩ := (hX _ _).1 hpb
    simp only [ys0, List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨i', hi', e⟩ := h1
    have hr : r < k.toUSize.toNat := by have := (List.getElem?_eq_some_iff.1 hi').1; omega
    obtain ⟨i'', hi'', hyr⟩ := hrow ⟨r, hr⟩
    have hii : i'' = i := Fin.ext (by
      have h2 : i''.1 = i' := Option.some.inj (hi''.symm.trans hi')
      rw [h2]; exact hinj _ _ (hlen _ (List.mem_of_getElem? hi')) (by omega) e)
    subst hii
    exact ⟨⟨r, hr⟩, hPr _, hyr.trans hb⟩

/-- **`distinct` keeps `Tab.WF`**: the runs branch gathers `x`'s values (`Vals.gather_wf`) beside the positions; the text
branch is a chain of operators that each keep it. -/
theorem distinct_wf {B : Obj} {x t : Tab .long B} (h : x.distinct = .ok t) (wx : x.WF) : t.WF := by
  simp only [distinct, bind, Except.bind] at h
  split at h; · cases h
  rename_i o ho
  cases o with
  | some t' =>
    cases h
    simp only [distinctRuns, bind, Except.bind, pure, Except.pure] at ho
    repeat' (split at ho <;> try cases ho)
    all_goals exact ⟨trivial, Vals.gather_wf ‹ValsB.gather _ _ x.val = _› wx.2⟩
  | none =>
    unfold distinctText at h
    simp only [bind, conv, pure] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨L, hL, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨H, hH, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨G, hG, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨F, hF, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨S, hS, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨D, hD, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨P, hP, h⟩ := h
    cases hc
    have wc : Tab.WF (⟨x.n, x.val, x.key⟩ : Tab B .long) := ⟨wx.2, wx.1⟩
    have wL := lam_wf hL wc.1 wc
    have hX : Vals.WF (A := .prod (.arr .long) .long) (n := L.n) (L.val, z) := ⟨wL.2, trivial⟩
    have wG := comp_wf hG ⟨wL.1, hX⟩ (atRow_wf hH hX)
    exact comp_wf h (comp_wf hP (dom_wf hD wx) (asc_wf hS (ran_wf hF wG))) wx

/-- **`distinct x` denotes `distinctDen`**, `firstOcc(x) x`: either branch (`distinctRuns_holds`,
`distinctText_holds`). -/
theorem distinct_holds {B : Obj} {x t : Tab .long B} (h : x.distinct = .ok t) (wx : x.WF) :
    rep t = distinctDen x.Holds := by
  funext j b; apply propext
  simp only [distinct, bind, Except.bind] at h
  split at h; · cases h
  rename_i o ho
  cases o with
  | some t' => cases h; exact distinctRuns_holds ho wx j b
  | none => exact distinctText_holds h wx j b

/-- **What `iascPos` answering means**: the column is short, its keys passed `keysArePos`, and `kasc` answered on its
values' columns with the grade `p`, which is the answer's value side beside the positions. -/
theorem iascPos_ok {B : Obj} {c : Tab .long B} {t : Tab .long .long} (h : c.iascPos = .ok (some t)) :
    c.n.toNat < 2 ^ 63 ∧ c.keysArePos = .ok true ∧ ∃ es vs p P, ValsB.cols c.val = .ok es ∧ kasc c.n es = .ok (vs, p) ∧
      Arr.pos c.n = .ok P ∧ ∃ h1 h2, t = ⟨c.n, P, Arr.mk p h1 h2⟩ := by
  unfold iascPos at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · simp at h
  rename_i hn
  split at h; · simp at h
  refine ⟨by omega, ?_⟩
  split at h; · simp at h
  rename_i v hk
  split at h; · simp at h
  rename_i hv
  refine ⟨by cases v <;> simp_all, ?_⟩
  split at h; · simp at h
  rename_i es hes
  split at h; · simp at h
  rename_i vs p ha
  split at h; · simp at h
  rename_i P hP
  simp only [Except.ok.injEq, Option.some.injEq] at h
  exact ⟨es, vs, p, P, hes, ha, hP, _, _, h.symm⟩

/-- **`iascPos c` denotes `iascDen`** where it answers: the keys are the positions (`keysArePos_pos`), so `c` is the side
`x = (c.val, pos)` read as pairs; the grade `gr` of `c.val`'s codes is the grade with `pos` appended
(`ascGrade_append`, `lexLe_pos`), whose codes tell any two rows apart, so `ascGrade_spec` puts them strictly in
code order and `ValsB.lt_of_codes` in `Obj.lt`: `x` read along `gr` is the one strictly ascending list of
`c`'s pairs (`lt_sorted_unique`), and the answer's row `r` is its `r`-th position. -/
theorem iascPos_holds {B : Obj} {c : Tab .long B} {t : Tab .long .long} (h : c.iascPos = .ok (some t)) (wc : c.WF) :
    rep t = iascDen c.Holds := by
  obtain ⟨hn, hk, es, vs, p, P, hes, ha, hP, h1, h2, rfl⟩ := iascPos_ok h
  have hPe : P.enc = .pos := by simp only [Arr.pos, Except.ok.injEq] at hP; subst hP; rfl
  have hwf := ValsB.cols_wf c.val hes
  obtain ⟨cs, hcs, hraw, -⟩ := kasc_grade ha hwf
  -- the pair side `x` and its columns `E`
  let x : Vals (.prod B .long) c.n := (c.val, P)
  let E := es ++ [(.atom .i64, .pos)]
  have hE : ValsB.cols x = .ok E := by
    show (do pure ((← ValsB.cols c.val) ++ (← ValsB.cols (o := false) (A := .long) P))) = _
    rw [hes]; show Except.ok (es ++ [(.atom .i64, P.enc)]) = _; rw [hPe]
  obtain ⟨cp, hcp⟩ : ∃ c', ascCol c.n (.atom .i64, .pos) = .ok c' := by
    simp [ascCol, ascWords, ascOrd, ascLayout, orderKind, foRWords, Functor.map, Except.map,
      show c.n.toNat ≤ 9223372036854775808 by omega]
  have hcE : E.mapM (ascCol c.n) = .ok (cs ++ [cp]) := by
    simp [E, List.mapM_append, hcs, hcp, bind, Except.bind, pure, Except.pure]
  have wx : ValsB.WFOn x (fun _ => True) := ⟨wc.2, trivial⟩
  -- the grade: `pos` appended decides nothing
  let gr := ascGrade c.n.toNat (ascKeys c.n es)
  have hgE : ascGrade c.n.toNat (ascKeys c.n E) = gr := by
    rw [ascKeys_append]; exact ascGrade_append (fun y z hyz hz => lexLe_pos (by omega) [] hyz hz) _
  obtain ⟨hperm, hsort⟩ := ascGrade_spec c.n.toNat (ascKeys c.n E)
  rw [hgE] at hperm hsort
  have hlen : gr.length = c.n.toNat := by simpa using hperm.length_eq
  have hlt : ∀ r (hr : r < gr.length), gr[r] < c.n.toNat := fun r hr =>
    List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem hr))
  have hnd : gr.Nodup := hperm.nodup_iff.2 (List.nodup_range)
  let σ : Fin c.n.toNat → Fin c.n.toNat := fun r => ⟨gr[r.1]'(by omega), hlt _ _⟩
  -- the keys and the positions
  have hof : ∀ a < 2 ^ 63, (Int64.ofNat a).toInt = a := fun a h => Int64.toInt_ofNat_of_lt h
  have hPr : ∀ r : Fin c.n.toNat, ValsB.row (o := false) (A := .long) P r = Int64.ofNat r.1 := fun r =>
    Int64.toInt_inj.1 (by rw [Arr.pos_row_toInt hP hn r, hof _ (by omega)])
  have hkey : ∀ r : Fin c.n.toNat, c.key.row r = Int64.ofNat r.1 := fun r =>
    Int64.toInt_inj.1 (by rw [keysArePos_pos hk hn r, hof _ (by omega)])
  have hgr : ∀ r : Fin c.n.toNat, ValsB.row (o := false) (A := .long) (Arr.mk (t := .i64) p h1 h2) r =
      Int64.ofNat (σ r).1 := fun r => by
    rw [Vals.row_atom (t := .i64), Arr.get_i64]
    change ((Enc.raw .i64 c.n p)[r.1]?.getD 0).toInt64 = _
    rw [hraw, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem (by have := hlen; simp only [gr] at this; omega)]; rfl
  -- `x` along the grade is strictly ascending
  let ys := List.ofFn fun r => ValsB.row x (σ r)
  have hseen : ∀ q, seenKey c.n E q = seenKey c.n es q ++ seenKey c.n [(.atom .i64, .pos)] q := fun q => by
    simp [seenKey, E, ascKeys_append]
  have hys : ys.Pairwise (Obj.lt (.prod B .long)) := List.pairwise_ofFn.2 fun a b hab => by
    have hab' : a.1 < b.1 := hab
    have hs := List.pairwise_iff_getElem.1 hsort a.1 b.1 (by omega) (by omega) hab'
    have hne : seenKey c.n E (σ a).1 ≠ seenKey c.n E (σ b).1 := fun e => by
      rw [hseen, hseen, seenKey_pos (σ a).2, seenKey_pos (σ b).2] at e
      have e2 := congrArg UInt64.toNat (List.cons.inj (List.append_inj_right' e rfl)).1
      rw [Lang.ordCode_i64_nonneg (by have := (σ a).2; omega), Lang.ordCode_i64_nonneg (by have := (σ b).2; omega)] at e2
      have e3 : (σ a).1 = (σ b).1 := by omega
      have := (List.Nodup.getElem_inj_iff hnd).1 e3
      omega
    exact ValsB.lt_of_codes x _ wx hE hcE (σ a) (σ b) trivial trivial (lexLe_lt _ hs.1 hne)
  -- whose elements are `c`'s pairs
  have hmem : ∀ b : (Obj.prod B .long).El, b ∈ ys ↔ c.Holds b.2 b.1 := fun ⟨v, i⟩ => by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨r, e⟩
      exact ⟨σ r, by rw [hkey]; rw [← e]; exact (hPr (σ r)).symm, by rw [← e]; rfl⟩
    · rintro ⟨q, hq, hv⟩
      obtain ⟨r, hr, e⟩ := List.getElem_of_mem (hperm.mem_iff.2 (List.mem_range.2 q.2))
      refine ⟨⟨r, by omega⟩, ?_⟩
      have hσ : σ ⟨r, by omega⟩ = q := Fin.ext e
      show (c.val.row (σ ⟨r, _⟩), ValsB.row (o := false) (A := .long) P (σ ⟨r, _⟩)) = (v, i)
      rw [hσ, hPr, ← hkey, hq, hv]
  funext j i; apply propext
  unfold iascDen
  show (∃ r, ValsB.row (o := false) (A := .long) P r = j ∧
    ValsB.row (o := false) (A := .long) (Arr.mk (t := .i64) p h1 h2) r = i) ↔ _
  constructor
  · rintro ⟨r, hj, hi⟩
    refine ⟨c.val.row (σ r), ys, hys, hmem, r.1, ?_, by rw [← hj, hPr]⟩
    rw [List.getElem?_ofFn, dif_pos r.2]
    show some (c.val.row (σ r), ValsB.row (o := false) (A := .long) P (σ r)) = _
    rw [hPr, ← hgr, hi]
  · rintro ⟨v, ys', hs', hm', k, hk', rfl⟩
    rw [lt_sorted_unique hs' hys fun b => (hm' b).trans (hmem b).symm, List.getElem?_ofFn] at hk'
    split at hk'; swap; · cases hk'
    rename_i hkn
    have e := Option.some.inj hk'
    refine ⟨⟨k, hkn⟩, hPr _, ?_⟩
    rw [hgr, ← hPr]; exact congrArg Prod.snd e

/-- **`iascPairs` keeps `Tab.WF`**: the key and the position side of `asc` of the pairs. -/
theorem iascPairs_wf {I B : Obj} {c : Tab I B} {t : Tab .long I} (h : c.iascPairs = .ok t) (wc : c.WF) : t.WF := by
  simp only [iascPairs, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i T hT; cases h
  have w := asc_wf hT (⟨⟨wc.2, wc.1⟩, ⟨wc.2, wc.1⟩⟩ : Tab.WF (⟨c.n, (c.val, c.key), (c.val, c.key)⟩ : Tab (.prod B I) (.prod B I)))
  exact ⟨w.1, w.2.2⟩

/-- **`iascPairs c` denotes `iascDen`**: `asc` of the pairs `(c i, i)` (`asc_holds`), each read at its position. -/
theorem iascPairs_holds {I B : Obj} {c : Tab I B} {t : Tab .long I} (h : c.iascPairs = .ok t) (wc : c.WF) :
    rep t = iascDen c.Holds := by
  simp only [iascPairs, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i T hT; cases h
  have e := asc_holds hT (⟨⟨wc.2, wc.1⟩, ⟨wc.2, wc.1⟩⟩ : Tab.WF (⟨c.n, (c.val, c.key), (c.val, c.key)⟩ : Tab (.prod B I) (.prod B I)))
  have hp : (fun b => ∃ d, Tab.Holds (⟨c.n, (c.val, c.key), (c.val, c.key)⟩ : Tab (.prod B I) (.prod B I)) b d) =
      fun p : (Obj.prod B I).El => c.Holds p.2 p.1 := by
    funext ⟨v, i⟩; apply propext
    constructor
    · rintro ⟨_, r, hr, -⟩; exact ⟨r, congrArg Prod.snd hr, congrArg Prod.fst hr⟩
    · rintro ⟨r, hk, hv⟩; exact ⟨_, r, Prod.ext hv hk, rfl⟩
  funext j i; apply propext
  unfold iascDen; rw [← hp, ← e]
  show (∃ r, T.key.row r = j ∧ (T.val.row r).2 = i) ↔ ∃ v, ∃ r, T.key.row r = j ∧ T.val.row r = (v, i)
  constructor
  · rintro ⟨r, hj, hi⟩; exact ⟨(T.val.row r).1, r, hj, by rw [← hi]⟩
  · rintro ⟨v, r, hj, hv⟩; exact ⟨r, hj, by rw [hv]⟩

/-- **`iasc` keeps `Tab.WF`**: `iascPos` answers two plain `i64` columns, else `iascPairs_wf`. -/
theorem iasc_wf {I B : Obj} {c : Tab I B} {t : Tab .long I} (h : c.iasc = .ok t) (wc : c.WF) : t.WF := by
  unfold iasc at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i o _
    cases o with
    | some t' => cases h; exact ⟨trivial, trivial⟩
    | none => exact iascPairs_wf h wc
  · exact iascPairs_wf h wc

/-- **`iasc c` denotes `iascDen`**: either branch (`iascPos_holds`, `iascPairs_holds`). -/
theorem iasc_holds {I B : Obj} {c : Tab I B} {t : Tab .long I} (h : c.iasc = .ok t) (wc : c.WF) :
    rep t = iascDen c.Holds := by
  unfold iasc at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i o ho
    cases o with
    | some t' => cases h; exact iascPos_holds ho wc
    | none => exact iascPairs_holds h wc
  · exact iascPairs_holds h wc

/-- **What `runsOf` gives a caller that gathered its first rows**: the first rows `firstsOf g` of a key `g` on the rows
(their words `f`, plain), the keys are the positions, `g` agrees with the values, and equal keys sit in one run
(`kseen_sorted`, `lexLe_runs`). -/
theorem runsOf_spec {B : Obj} {x : Tab .long B} {k : Nat} {f : Enc} (h : x.runsOf = .ok (some (k, f))) (wx : x.WF)
    {y : Vals B k.toUSize} (hy : ValsB.gather k.toUSize f x.val = .ok y) :
    ∃ es g', ValsB.cols x.val = .ok es ∧ kseen x.n es = .ok (k, g', f) ∧
      k = (firstsOf (seenKey x.n es) x.n.toNat).length ∧
      Enc.raw .i64 k.toUSize f = ((firstsOf (seenKey x.n es) x.n.toNat).map Nat.toUInt64).toArray ∧ hasNul f = false ∧
      x.n.toNat < 2 ^ 63 ∧ (∀ i : Fin x.n.toNat, x.key.row i = Int64.ofNat i.1) ∧
      (∀ i i' : Fin x.n.toNat, seenKey x.n es i = seenKey x.n es i' ↔ x.val.row i = x.val.row i') ∧
      ∀ a b c, a ≤ b → b ≤ c → c < x.n.toNat → seenKey x.n es a = seenKey x.n es c →
        seenKey x.n es b = seenKey x.n es a := by
  obtain ⟨hn, hk, es, g, hes, hks⟩ := runsOf_ok h
  obtain ⟨hkF, -, hf⟩ := kseen_ok hks
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := x.n.toNat_lt_size
  have hkn : k ≤ x.n.toNat := by
    rw [hkF]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hkU : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
  have hnub : Vals.nub x.val = .ok ⟨k.toUSize, y⟩ := by
    simp only [Vals.nub, show ¬ 2 ^ 63 ≤ x.n.toNat by omega, ↓reduceIte, hes, hks, hy, bind, Except.bind,
      Functor.map, Except.map]
  refine ⟨es, g, hes, hks, hkF, ?_, ?_, hn, fun i => ?_, Vals.seenKey_iff_row hnub wx.2 hes, lexLe_runs _ (kseen_sorted hks)⟩
  · rw [hf]; exact (wordsFoR_closed _ (by rw [hkU, hkF]; simp)).2.1
  · rw [hf]; exact hasNul_wordsFoR _
  · exact Int64.toInt_inj.1 (by rw [keysArePos_pos hk hn i, Int64.toInt_ofNat_of_lt (by omega)])

/-- **What `runsBy` answering means**: `v` has `c`'s rows and position keys, `c` is in runs (`runsOf`) with `k ≥ 1`
groups, and `e` is `runEnds` of their first rows. -/
theorem runsBy_ok {C D : Obj} {c : Tab .long C} {v : Tab .long D} {k : Nat} {f e : Enc}
    (h : c.runsBy v = .ok (some (k, f, e))) :
    v.n = c.n ∧ c.runsOf = .ok (some (k, f)) ∧ 0 < k ∧ v.keysArePos = .ok true ∧ runEnds c.n k.toUSize f = .ok e := by
  by_cases hn : v.n = c.n
  swap
  · simp [runsBy, hn, pure, Except.pure] at h
  simp only [runsBy, hn, ne_eq, not_true_eq_false, ↓reduceIte] at h
  cases hr : c.runsOf with
  | error s => simp [hr, bind, Except.bind] at h
  | ok o =>
  rcases o with _ | ⟨k', f'⟩
  · simp [hr, bind, Except.bind, pure, Except.pure] at h
  by_cases hk : k' = 0
  · simp [hr, hk, bind, Except.bind, pure, Except.pure] at h
  cases hv : v.keysArePos with
  | error s => simp [hr, hk, hv, bind, Except.bind] at h
  | ok b =>
  cases b
  · simp [hr, hk, hv, bind, Except.bind, pure, Except.pure] at h
  cases he : runEnds c.n k'.toUSize f' with
  | error s => simp [hr, hk, hv, he, bind, Except.bind] at h
  | ok e' =>
  simp [hr, hk, hv, he, bind, Except.bind, pure, Except.pure] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2 h3
  exact ⟨by first | rfl | assumption, by first | rfl | assumption, by omega, by first | rfl | assumption,
    by first | rfl | assumption⟩

/-- **`runEnds` answers each run's last row**: row `r` is the next run's first row less one, the last run's `n - 1`. -/
theorem runEnds_raw {n k : USize} {f e : Enc} (h : runEnds n k f = .ok e) (hfn : hasNul f = false) (hk : 0 < k.toNat) :
    hasNul e = false ∧ ∀ r < k.toNat, (Enc.raw .i64 k e)[r]?.getD 0 =
      if r + 1 < k.toNat then (Enc.raw .i64 k f)[r + 1]?.getD 0 - 1 else n.toUInt64 - 1 := by
  unfold runEnds at h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨s, hs, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨nx, hnx, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨mm, hmm, h⟩ := h
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hk1 : (k - 1).toNat = k.toNat - 1 := by
    rw [USize.toNat_sub_of_le k 1 (USize.le_iff_toNat_le.2 (by rw [USize.toNat_one]; omega)), USize.toNat_one]
  have hkU := k.toNat_lt_size
  have hS := shiftCol_raw hs
  have hG := kgather_word hnx hfn
  have hM := (colMap_post hmm).2
  have hmn : hasNul mm = false := (colMap_closed (by simp [kscanStream]) hmm).2.2
  obtain ⟨hsz1, -, hsc⟩ := kscatter_words h hmn
  obtain ⟨-, hfill, hlast⟩ := (scatterWords_spec _ _ _ _).2 _ hsc
  have hix : ∀ j < (k - 1).toNat, ixAt (Enc.raw .i64 (k - 1) .pos) j = j := fun j hj => by
    rw [ixAt, raw_pos_word hj]; simp; omega
  refine ⟨Verify.kscatter_plain h hmn, fun r hr => ?_⟩
  split
  · rename_i hr1
    have hr' : r < (k - 1).toNat := by omega
    have e1 := hlast r (by omega) (fun k'' h1 h2 => by rw [hix _ (by omega), hix _ hr']; omega)
    rw [hix _ hr'] at e1
    rw [e1, Option.getD_some]
    obtain ⟨-, hw⟩ := hG r hr'
    have hsr : ((Enc.raw .i64 (k - 1) s)[r]?.getD 0).toNat = r + 1 := by rw [hS r hr']; simp; omega
    have em := hM r hr'
    rw [hw, hsr] at em
    simp only [Op.eval, Except.ok.injEq] at em
    rw [← em]
    first | grind | simp only [UInt64.sub_eq_add_neg, UInt64.zero_add, UInt64.add_comm]
  · rename_i hr1
    have e1 := hfill r hr (fun k' hk' => by rw [hix _ (by omega)]; omega)
    rw [e1, Option.getD_some]

/-- **The rows gathered at the first rows**: row `r` of `y` is `c`'s row `F[r]`. -/
theorem runs_row {C : Obj} {c : Tab .long C} {k : Nat} {f : Enc} {F : List Nat} {y : Vals C k.toUSize}
    (hy : ValsB.gather k.toUSize f c.val = .ok y) (hkF : k = F.length) (hkU : k.toUSize.toNat = k)
    (hrf : Enc.raw .i64 k.toUSize f = (F.map Nat.toUInt64).toArray) (hFn : ∀ p ∈ F, p < c.n.toNat)
    (r : Fin k.toUSize.toNat) :
    ∃ i : Fin c.n.toNat, i.1 = F[r.1]'(by omega) ∧ ValsB.row y r = c.val.row i := by
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := c.n.toNat_lt_size
  obtain ⟨i, ei, hr⟩ := ValsB.gather_row c.val hy r
  refine ⟨i, ?_, hr⟩
  have hr' : r.1 < F.length := by omega
  rw [← ei, hrf]
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hr', Option.map_some,
    Option.getD_some]
  have := hFn _ (List.getElem_mem hr'); simp <;> omega

/-- **`runEnds`'s rows on runs**: row `r` is the next run's first row less one, `n - 1` for the last run. -/
theorem runs_end {n : USize} {k : Nat} {f e : Enc} {F : List Nat} (he : runEnds n k.toUSize f = .ok e)
    (hfn : hasNul f = false) (hkU : k.toUSize.toNat = k) (hkF : k = F.length) (hk0 : 0 < k)
    (hrf : Enc.raw .i64 k.toUSize f = (F.map Nat.toUInt64).toArray) (hFn : ∀ p ∈ F, p < n.toNat)
    (hsort : F.Pairwise (· < ·)) (hn : n.toNat < 2 ^ 63) :
    hasNul e = false ∧ ∀ r < k, ((Enc.raw .i64 k.toUSize e)[r]?.getD 0).toNat = F[r + 1]?.getD n.toNat - 1 := by
  obtain ⟨hen, hER⟩ := runEnds_raw he hfn (by omega)
  refine ⟨hen, fun r hr => ?_⟩
  subst hkF
  rw [hER r (by omega)]
  split
  · rename_i hr1
    have hr1' : r + 1 < F.length := by omega
    have hl := List.pairwise_iff_getElem.1 hsort r (r + 1) (by omega) hr1' (by omega)
    have hF1 := hFn _ (List.getElem_mem hr1')
    rw [hrf]
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hr1', Option.map_some,
      Option.getD_some]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp <;> omega))]
    simp <;> omega
  · rename_i hr1
    have hn1 : F[r + 1]? = none := List.getElem?_eq_none (by omega)
    rw [hn1, Option.getD_none]
    have hnU := n.toNat_lt_size
    have := hFn _ (List.getElem_mem (show r < F.length by omega))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp <;> omega))]
    simp <;> omega

/-- **`aggregate` on runs**: the keys of `c` the positions and its values in runs (`runsOf_spec`), group `r` of
`distinct(c)` (`distinctRuns_holds`) is the interval of positions from its first row `F[r]` up to the next run's
(`runs_interval`), the ascending list `Λ` makes of it, where `byDen` reads `F'`. -/
theorem byRuns_iff {C D : Obj} {c : Tab .long C} {k : Nat} {f : Enc} (hr : c.runsOf = .ok (some (k, f)))
    (wc : c.WF) {P : Arr .i64 k.toUSize} (hP : Arr.pos k.toUSize = .ok P) {y : Vals C k.toUSize}
    (hy : ValsB.gather k.toUSize f c.val = .ok y) {g : Nat → List UInt64}
    (hkF : k = (firstsOf g c.n.toNat).length)
    (hrf : Enc.raw .i64 k.toUSize f = ((firstsOf g c.n.toNat).map Nat.toUInt64).toArray) (hn : c.n.toNat < 2 ^ 63)
    (hkey : ∀ i : Fin c.n.toNat, c.key.row i = Int64.ofNat i.1)
    (hK : ∀ i i' : Fin c.n.toNat, g i = g i' ↔ c.val.row i = c.val.row i')
    (hrun : ∀ a b d, a ≤ b → b ≤ d → d < c.n.toNat → g a = g d → g b = g a)
    (F' : _root_.Rel (Obj.El (.arr .long)) (Obj.El D)) (j : Obj.El .long) (b : C.El) (w : D.El) :
    Lang.byDen c.Holds F' j (b, w) ↔ ∃ r, ∃ hr : r < (firstsOf g c.n.toNat).length, j = Int64.ofNat r ∧
      (∃ i : Fin c.n.toNat, i.1 = (firstsOf g c.n.toNat)[r] ∧ c.val.row i = b) ∧
      F' ((List.range' (firstsOf g c.n.toNat)[r]
        ((firstsOf g c.n.toNat)[r + 1]?.getD c.n.toNat - (firstsOf g c.n.toNat)[r])).map Int64.ofNat) w := by
  have hd : c.distinctRuns = .ok (some ⟨k.toUSize, P, y⟩) := by
    simp [distinctRuns, hr, hP, hy, bind, Except.bind, pure, Except.pure]
  have hD := distinctRuns_holds hd wc
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := c.n.toNat_lt_size
  have hkn : (firstsOf g c.n.toNat).length ≤ c.n.toNat := by
    unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hFn : ∀ p ∈ firstsOf g c.n.toNat, p < c.n.toNat := fun p hp => firsts_lt _ _ hp
  have hsort := (firsts_spec g c.n.toNat).1
  have hI := fun r (hr : r < (firstsOf g c.n.toNat).length) i (hi : i < c.n.toNat) => runs_interval hrun hr hi
  generalize firstsOf g c.n.toNat = F at hkF hrf hFn hsort hI hkn ⊢
  subst hkF
  have hKU : F.length.toUSize.toNat = F.length := USize.toNat_ofNat_of_lt' (by omega)
  have hyr := runs_row hy rfl hKU hrf hFn
  -- the end of run `r`: the next first row, or `n`
  obtain ⟨E, hEd⟩ : ∃ E : Nat → Nat, ∀ r, F[r + 1]?.getD c.n.toNat = E r := ⟨_, fun _ => rfl⟩
  simp only [hEd] at hI ⊢
  have hE : ∀ r (hr : r < F.length), F[r] < E r ∧ E r ≤ c.n.toNat := fun r hr => by
    rw [← hEd]
    cases h1 : F[r + 1]? with
    | none => exact ⟨hFn _ (List.getElem_mem hr), le_rfl⟩
    | some w =>
      obtain ⟨hw, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      exact ⟨List.pairwise_iff_getElem.1 hsort r (r + 1) hr hw (by omega), (hFn _ (List.getElem_mem hw)).le⟩
  have hof : ∀ a < 2 ^ 63, (Int64.ofNat a).toInt = a := fun a h => Int64.toInt_ofNat_of_lt h
  have hinj : ∀ a c, a < 2 ^ 63 → c < 2 ^ 63 → Int64.ofNat a = Int64.ofNat c → a = c := fun a c ha hc e => by
    have := congrArg Int64.toInt e; rw [hof a ha, hof c hc] at this; exact_mod_cast this
  have hlt : ∀ a c, a < 2 ^ 63 → c < 2 ^ 63 → (Obj.lt .long (Int64.ofNat a) (Int64.ofNat c) ↔ a < c) :=
    fun a c ha hc => by rw [Obj.lt_atom, Int64.lt_iff_toInt_lt, hof a ha, hof c hc]; omega
  have hPr : ∀ r : Fin F.length.toUSize.toNat, ValsB.row (o := false) (A := .long) P r = Int64.ofNat r.1 := fun r =>
    Int64.toInt_inj.1 (by rw [Arr.pos_row_toInt hP (by omega) r, hof _ (by omega)])
  -- `distinct(c)` and its groups on runs
  have hdist : ∀ r (hr : r < F.length) b, distinctDen c.Holds (Int64.ofNat r) b ↔
      ∃ i : Fin c.n.toNat, i.1 = F[r] ∧ c.val.row i = b := fun r hr b => by
    rw [← hD]
    constructor
    · rintro ⟨r', h1, h2⟩
      rw [hPr] at h1
      have e := hinj _ _ (by omega) (by omega) h1
      obtain ⟨i, hi, hyi⟩ := hyr r'
      exact ⟨i, by rw [hi]; simp only [e], hyi ▸ h2⟩
    · rintro ⟨i, hi, hb⟩
      obtain ⟨i', hi', hyi⟩ := hyr ⟨r, by omega⟩
      have : i' = i := Fin.ext (by rw [hi, hi'])
      exact ⟨⟨r, show r < F.length.toUSize.toNat by omega⟩, hPr _, by rw [hyi, this, hb]⟩
  have hGr : ∀ r (hr : r < F.length) p, Lang.groupDen c.Holds (Int64.ofNat r) p ↔
      ∃ i : Fin c.n.toNat, p = Int64.ofNat i.1 ∧ F[r] ≤ i.1 ∧ i.1 < E r := fun r hr p => by
    have hF0 : F[r] < c.n.toNat := hFn _ (List.getElem_mem hr)
    constructor
    · rintro ⟨b, hb, i, hi, hib⟩
      obtain ⟨i0, hi0, hb0⟩ := (hdist r hr b).1 hb
      refine ⟨i, by rw [← hi, hkey], (hI r hr i.1 i.2).1 ?_⟩
      have := (hK i i0).2 (hib.trans hb0.symm)
      rw [this, hi0]
    · rintro ⟨i, rfl, h1, h2⟩
      have hg := (hI r hr i.1 i.2).2 ⟨h1, h2⟩
      refine ⟨c.val.row ⟨F[r], hF0⟩, (hdist r hr _).2 ⟨⟨F[r], hF0⟩, rfl, rfl⟩, i, hkey i, ?_⟩
      exact (hK i ⟨F[r], hF0⟩).1 hg
  -- `Λ` of group `r`: its interval of positions, ascending
  have hL : ∀ r (hr : r < F.length), Lang.lamDen (Lang.groupDen c.Holds) (Int64.ofNat r)
      ((List.range' F[r] (E r - F[r])).map Int64.ofNat) := fun r hr => by
    obtain ⟨h1, h2⟩ := hE r hr
    rw [Lang.lamDen_iff]
    refine ⟨?_, fun q => ?_⟩
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_range' (s := F[r]) (n := E r - F[r])).imp_of_mem fun ha hb hab => ?_
      rw [List.mem_range'_1] at ha hb
      exact (hlt _ _ (by omega) (by omega)).2 hab
    · rw [hGr r hr, List.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨hi1, hi2⟩ := List.mem_range'_1.1 hi
        rw [Nat.add_sub_cancel' h1.le] at hi2
        exact ⟨⟨i, by omega⟩, rfl, hi1, hi2⟩
      · rintro ⟨i, rfl, h3, h4⟩
        exact ⟨i.1, List.mem_range'_1.2 ⟨h3, by omega⟩, rfl⟩
  show distinctDen c.Holds j b ∧ _ ↔ _
  constructor
  · rintro ⟨hdc, _, ⟨rfl, -⟩, ys, hl, hF⟩
    obtain ⟨r, hj, -⟩ := (hD j b).2 hdc
    rw [hPr] at hj; subst hj
    have hr' : r.1 < F.length := by have := r.2; dsimp only at this; omega
    have := Lang.lamDen_unique _ hl (hL r.1 hr'); subst this
    exact ⟨r.1, hr', rfl, (hdist r.1 hr' b).1 hdc, hF⟩
  · rintro ⟨r, hr, rfl, hb, hF⟩
    obtain ⟨h1, h2⟩ := hE r hr
    have hp := (hGr r hr _).2 ⟨⟨F[r], by omega⟩, rfl, le_rfl, h1⟩
    exact ⟨(hdist r hr b).2 hb, _, ⟨rfl, _, hp, hp⟩, _, hL r hr, hF⟩

open scoped Rel.Core.Rel in
/-- **`lastBy` on runs denotes `lastByDen`**: group `r`'s list is its interval of positions (`byRuns_iff`), whose last
is `runEnds`'s row `r`, where `v` is read. -/
theorem lastByRuns_holds {C D : Obj} {c : Tab .long C} {v : Tab .long D} {k : Nat} {f e : Enc}
    (h : c.runsBy v = .ok (some (k, f, e))) (wc : c.WF) {P : Arr .i64 k.toUSize}
    (hP : Arr.pos k.toUSize = .ok P) {y : Vals C k.toUSize} {z : Vals D k.toUSize}
    (hy : ValsB.gather k.toUSize f c.val = .ok y) (hz : ValsB.gather k.toUSize e v.val = .ok z)
    (j : Obj.El .long) (q : (Obj.prod C D).El) :
    (⟨k.toUSize, P, (y, z)⟩ : Tab .long (.prod C D)).Holds j q ↔ Lang.lastByDen c.Holds v.Holds j q := by
  obtain ⟨hvn, hr, hk0, hvk, he⟩ := runsBy_ok h
  obtain ⟨es, -, -, -, hkF, hrf, hfn, hn, hkey, hK, hrun⟩ := runsOf_spec hr wc hy
  obtain ⟨c', d'⟩ := q
  refine Iff.trans ?_ (byRuns_iff hr wc hP hy hkF hrf hn hkey hK hrun
    ((Core.Rel.graph fun p : Obj.El (.prod (.arr .long) .long) => p.1 ++ [p.2])° ≫ Core.Rel.graph Prod.snd ≫ v.Holds)
    j c' d').symm
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := c.n.toNat_lt_size
  have hkn : (firstsOf (seenKey c.n es) c.n.toNat).length ≤ c.n.toNat := by
    unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hFn : ∀ p ∈ firstsOf (seenKey c.n es) c.n.toNat, p < c.n.toNat := fun p hp => firsts_lt _ _ hp
  have hsort := (firsts_spec (seenKey c.n es) c.n.toNat).1
  generalize firstsOf (seenKey c.n es) c.n.toNat = F at hkF hrf hFn hsort hkn ⊢
  subst hkF
  have hKU : F.length.toUSize.toNat = F.length := USize.toNat_ofNat_of_lt' (by omega)
  have hyr := runs_row hy rfl hKU hrf hFn
  have hER := (runs_end he hfn hKU rfl hk0 hrf hFn hsort hn).2
  obtain ⟨E, hEd⟩ : ∃ E : Nat → Nat, ∀ r, F[r + 1]?.getD c.n.toNat = E r := ⟨_, fun _ => rfl⟩
  simp only [hEd]
  have hE : ∀ r (hr : r < F.length), F[r] < E r ∧ E r ≤ c.n.toNat := fun r hr => by
    rw [← hEd]
    cases h1 : F[r + 1]? with
    | none => exact ⟨hFn _ (List.getElem_mem hr), le_rfl⟩
    | some w =>
      obtain ⟨hw, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      exact ⟨List.pairwise_iff_getElem.1 hsort r (r + 1) hr hw (by omega), (hFn _ (List.getElem_mem hw)).le⟩
  have hof : ∀ a < 2 ^ 63, (Int64.ofNat a).toInt = a := fun a h => Int64.toInt_ofNat_of_lt h
  have hinj : ∀ a c, a < 2 ^ 63 → c < 2 ^ 63 → Int64.ofNat a = Int64.ofNat c → a = c := fun a c ha hc e => by
    have := congrArg Int64.toInt e; rw [hof a ha, hof c hc] at this; exact_mod_cast this
  have hPr : ∀ r : Fin F.length.toUSize.toNat, ValsB.row (o := false) (A := .long) P r = Int64.ofNat r.1 := fun r =>
    Int64.toInt_inj.1 (by rw [Arr.pos_row_toInt hP (by omega) r, hof _ (by omega)])
  have hvkey : ∀ i : Fin v.n.toNat, v.key.row i = Int64.ofNat i.1 := fun i =>
    Int64.toInt_inj.1 (by rw [keysArePos_pos hvk (by rw [hvn]; exact hn) i, hof _ (by have := i.2; have := congrArg USize.toNat hvn; omega)])
  -- row `r` of `z`: `v` at `E r - 1`
  have hzr : ∀ r : Fin F.length.toUSize.toNat, ∃ i : Fin v.n.toNat, i.1 = E r.1 - 1 ∧ ValsB.row z r = v.val.row i :=
    fun r => by
      obtain ⟨i, ei, hr⟩ := ValsB.gather_row v.val hz r
      exact ⟨i, by rw [← ei, hER r.1 (by omega), hEd], hr⟩
  -- the interval's list ends at `E r - 1`
  have hlast : ∀ r (hr : r < F.length), (List.range' F[r] (E r - F[r])).map Int64.ofNat =
      (List.range' F[r] (E r - 1 - F[r])).map Int64.ofNat ++ [Int64.ofNat (E r - 1)] := fun r hr => by
    obtain ⟨h1, -⟩ := hE r hr
    rw [show E r - F[r] = (E r - 1 - F[r]) + 1 by omega, List.range'_concat, List.map_append, List.map_singleton]
    congr 3; omega
  show (∃ s, ValsB.row (o := false) (A := .long) P s = j ∧ (ValsB.row y s, ValsB.row z s) = (c', d')) ↔ _
  constructor
  · rintro ⟨s, hj, hq⟩
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    rw [hPr] at hj; subst hj
    have hr' : s.1 < F.length := by omega
    obtain ⟨h1, h2⟩ := hE s.1 hr'
    obtain ⟨i, hi, hyi⟩ := hyr s
    obtain ⟨i', hi', hzi⟩ := hzr s
    refine ⟨s.1, hr', rfl, ⟨i, hi, hyi.symm⟩, ((List.range' F[s.1] (E s.1 - 1 - F[s.1])).map Int64.ofNat,
      Int64.ofNat (E s.1 - 1)), ?_, _, rfl, i', by rw [hvkey, hi'], hzi.symm⟩
    show _ = _
    rw [hlast s.1 hr']
  · rintro ⟨r, hr, rfl, ⟨i, hi, hb⟩, pr, hpr, x, rfl, i', hk', hv'⟩
    obtain ⟨h1, h2⟩ := hE r hr
    change _ = pr.1 ++ [pr.2] at hpr
    rw [hlast r hr] at hpr
    have e2 := (List.append_inj' hpr rfl).2
    simp only [List.cons.injEq, and_true] at e2
    rw [hvkey, ← e2] at hk'
    have hii : i'.1 = E r - 1 := hinj _ _ (by have := i'.2; have := congrArg USize.toNat hvn; omega) (by omega) hk'
    let s : Fin F.length.toUSize.toNat := ⟨r, by omega⟩
    obtain ⟨i0, hi0, hyi⟩ := hyr s
    obtain ⟨i3, hi3, hzi⟩ := hzr s
    refine ⟨s, hPr s, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨hyi.trans ?_, hzi.trans ?_⟩
    · rw [show i0 = i from Fin.ext (by rw [hi0, hi])]; exact hb
    · rw [show i3 = i' from Fin.ext (by rw [hi3, hii])]; exact hv'

/-- **`aggregate`'s text denotes `Lang.byDen`**: `distinct(c)` (`distinct_holds`), its groups `distinct(c) c°` (`comp_holds`,
`conv_holds`), `Λ` of them on their domain (`lam_den`) and `f` of each list, paired (`pair_holds`). -/
theorem byText_holds {C D : Obj} {c : Tab .long C}
    {f : {n : USize} → Vals (.arr .long) n → Except String (Tab (.arr .long) D)}
    {F : _root_.Rel (Obj.El (.arr .long)) (Obj.El D)}
    (hf : ∀ {n : USize} (X : Vals (.arr .long) n) U, f X = .ok U → Vals.WF X →
      U.WF ∧ ∀ xs w, U.Holds xs w ↔ (∃ i, X.row i = xs) ∧ F xs w)
    {t : Tab .long (.prod C D)} (h : byText c f = .ok t) (wc : c.WF) :
    t.WF ∧ rep t = Lang.byDen c.Holds F := by
  unfold byText at h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨d, hd, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨cc, hcc, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨G, hG, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨L, hL, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨U, hU, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨M, hM, h⟩ := h
  have wd := distinct_wf hd wc
  have wcc := conv_wf hcc wc
  have wG := comp_wf hG wd wcc
  have wL := lam_wf hL wG.1 wG
  obtain ⟨wU, hUH⟩ := hf L.val U hU wL.2
  have wM := comp_wf hM wL wU
  refine ⟨pair_wf h wd wM, ?_⟩
  have hdd := distinct_holds hd wc
  have hdH : ∀ j b, d.Holds j b ↔ distinctDen c.Holds j b := fun j b => by rw [← hdd]; rfl
  have hGH : ∀ j p, G.Holds j p ↔ Lang.groupDen c.Holds j p := fun j p => by
    rw [comp_holds hG wd wcc]
    exact exists_congr fun b => and_congr (hdH j b) (conv_holds hcc wc b p)
  have eG : G.Holds = Lang.groupDen c.Holds := funext fun j => funext fun p => propext (hGH j p)
  funext j q; apply propext
  show t.Holds j q ↔ _
  rw [pair_holds h wd wM]
  obtain ⟨b, w⟩ := q
  refine and_congr (hdH j b) ?_
  show M.Holds j w ↔ _
  rw [comp_holds hM wL wU]
  constructor
  · rintro ⟨ys, hL1, hU1⟩
    obtain ⟨⟨i, hi⟩, hlam⟩ := (lam_den hL wG.1 wG j ys).1 hL1
    obtain ⟨-, hF⟩ := (hUH ys w).1 hU1
    rw [eG] at hlam
    have hg : G.Holds j (G.val.row i) := ⟨i, hi, rfl⟩
    rw [hGH] at hg
    exact ⟨j, ⟨rfl, _, hg, hg⟩, ys, hlam, hF⟩
  · rintro ⟨_, ⟨rfl, p, hp, -⟩, ys, hlam, hF⟩
    rw [← eG] at hlam
    rw [← hGH] at hp
    obtain ⟨i, hi, -⟩ := hp
    have hL1 := (lam_den hL wG.1 wG j ys).2 ⟨⟨i, hi⟩, hlam⟩
    obtain ⟨i', -, hi'⟩ := id hL1
    exact ⟨ys, hL1, (hUH ys w).2 ⟨⟨i', hi'⟩, hF⟩⟩

/-- **`lastBy c v` denotes `Lang.lastByDen`** and keeps `Tab.WF`: the runs branch (`lastByRuns_holds`) or the text
(`byText_holds` with `last = unsnoc π₂` then `v`: `unsnoc_holds`, `outr_holds`). -/
theorem lastBy_holds {C D : Obj} {c : Tab .long C} {v : Tab .long D} {t : Tab .long (.prod C D)}
    (h : c.lastBy v = .ok t) (wc : c.WF) (wv : v.WF) : t.WF ∧ rep t = Lang.lastByDen c.Holds v.Holds := by
  unfold lastBy at h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨o, ho, h⟩ := h
  cases o with
  | some r =>
    obtain ⟨k, f, e⟩ := r
    dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨P, hP, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨y, hy, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨⟨trivial, Vals.gather_wf hy wc.2, Vals.gather_wf hz wv.2⟩,
      funext fun j => funext fun q => propext (lastByRuns_holds ho wc hP hy hz j q)⟩
  | none =>
    dsimp only at h
    refine byText_holds (fun X R hR wX => ?_) h wc
    rw [Except.bind_eq_ok'] at hR; obtain ⟨U, hU, hR⟩ := hR
    rw [Except.bind_eq_ok'] at hR; obtain ⟨O, hO, hR⟩ := hR
    rw [Except.bind_eq_ok'] at hR; obtain ⟨N, hN, hR⟩ := hR
    have wU := unsnoc_wf hU wX
    have wO := outr_wf hO wU.2
    have wN := comp_wf hN wU wO
    refine ⟨comp_wf hR wN wv, fun xs w => ?_⟩
    rw [comp_holds hR wN wv]
    constructor
    · rintro ⟨b, hN1, hv1⟩
      obtain ⟨pr, hU1, hO1⟩ := (comp_holds hN wU wO _ _).1 hN1
      obtain ⟨hx, e⟩ := (unsnoc_holds hU wX xs pr).1 hU1
      obtain ⟨-, e2⟩ := (outr_holds hO wU.2 pr b).1 hO1
      exact ⟨hx, pr, e, b, e2, hv1⟩
    · rintro ⟨hx, pr, e, b, e2, hv1⟩
      have hU1 := (unsnoc_holds hU wX xs pr).2 ⟨hx, e⟩
      obtain ⟨i, -, hi⟩ := id hU1
      exact ⟨b, (comp_holds hN wU wO _ _).2 ⟨pr, hU1, (outr_holds hO wU.2 pr b).2 ⟨⟨i, hi⟩, e2⟩⟩, hv1⟩

/-- A run's rows: `(range n).filter p` is the interval `[a, b)` where `p` holds exactly there. -/
theorem filter_range_Ico {a b n : Nat} (hab : a ≤ b) (hbn : b ≤ n) (p : Nat → Bool)
    (hp : ∀ q < n, p q = decide (a ≤ q ∧ q < b)) : (List.range n).filter p = List.range' a (b - a) := by
  rw [List.range_eq_range', show n = a + (b - a) + (n - b) by omega, ← List.range'_append_1, ← List.range'_append_1,
    List.filter_append, List.filter_append, Nat.zero_add]
  rw [List.filter_eq_nil_iff.2 fun q hq => ?_, List.filter_eq_self.2 fun q hq => ?_,
    List.filter_eq_nil_iff.2 fun q hq => ?_, List.nil_append, List.append_nil]
  all_goals (rw [List.mem_range'_1] at hq; rw [hp q (by omega)]; simp only [decide_eq_true_eq]; omega)

/-- `abs` of a word read as `Int64` (`Op.abs`) is its integer's magnitude, `2^63` at the null. -/
theorem _root_.Rel.Int64.natAbs_word (a : UInt64) : (if a.toInt64 < 0 then 0 - a else a).toNat = a.toInt64.toInt.natAbs := by
  have h := Tab.ti a
  have ha := a.toNat_lt
  by_cases h1 : a.toInt64 < 0
  · have h2 := Int64.lt_iff_toInt_lt.1 h1
    rw [if_pos h1, UInt64.toNat_sub]
    simp only [Int64.toInt_zero] at h2
    split at h <;> simp <;> omega
  · have h2 := mt Int64.lt_iff_toInt_lt.2 h1
    simp only [Int64.toInt_zero] at h2
    rw [if_neg h1]; split at h <;> omega

/-- **A sum no partial sum of which can wrap**: where `|a| ≤ B` for each of the `L.length` words and `L.length · B < 2^63`,
every partial sum stays inside `i64` and off the null, so `⦇[0, plus]⦈` at `i64` is the wrapping sum of the words. -/
theorem _root_.Rel.Lang.sumDen_fits {B : Nat} : ∀ L : List UInt64, (∀ a ∈ L, a.toInt64.toInt.natAbs ≤ B) → L.length * B < 2 ^ 63 →
    (∀ w, Lang.sumDen .i64 (L.map (QAtomicType.ofBits .i64)) w ↔ w = (L.foldl (· + ·) 0).toInt64) ∧
      (L.foldl (· + ·) 0).toInt64.toInt.natAbs ≤ L.length * B := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _ _; exact ⟨fun w => Lang.sumDen_nil (.inl rfl) w, by simp⟩
  | append_singleton L a ih =>
    intro hB hl
    have hm : (L ++ [a]).length * B = L.length * B + B := by simp [Nat.succ_mul]
    rw [hm] at hl ⊢
    obtain ⟨ih1, ih2⟩ := ih (fun b hb => hB b (List.mem_append_left _ hb)) (by omega)
    have ha := hB a (by simp)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize L.foldl (· + ·) 0 = S at ih1 ih2
    generalize L.length * B = m at ih2 hl
    have hnul : (Alg.nul : Int64).toInt = -2 ^ 63 := by decide
    have hadd : (S + a).toInt64.toInt = S.toInt64.toInt + a.toInt64.toInt := by
      rw [UInt64.toInt64_add, Int64.toInt_add]; apply Int.bmod_eq_of_le <;> omega
    refine ⟨fun w => ?_, by rw [hadd]; omega⟩
    -- no word is the null (`|b| ≤ B < 2^63`), so the sum skips none (owner decision O)
    have hf : ∀ M : List UInt64, (∀ b ∈ M, b ∈ L ++ [a]) →
        (M.map (QAtomicType.ofBits .i64)).filter (· ≠ Alg.nul) = M.map (QAtomicType.ofBits .i64) := fun M hM =>
      List.filter_eq_self.2 fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        have := hB b (hM b hb); have e : (QAtomicType.ofBits .i64 b).toInt = b.toInt64.toInt := rfl
        simp only [ne_eq, decide_eq_true_eq]; intro h; rw [h, hnul] at e; omega
    have hL : ∀ u, Lang.sumDen .i64 (L.map (QAtomicType.ofBits .i64)) u ↔
        Lang.foldDen (E := .long) (V := .long) (fun _ b => b = 0) (Lang.stepDen Ew.add) (L.map (QAtomicType.ofBits .i64)) u :=
      fun u => by rw [Lang.sumDen_long_iff, hf L fun b hb => List.mem_append_left _ hb]
    rw [Lang.sumDen_long_iff, hf _ fun b hb => hb, List.map_append, List.map_singleton]; erw [Lang.foldDen_snoc]
    have hS : S.toInt64 ≠ Alg.nul := fun e => by rw [e] at ih2; omega
    have hA : a.toInt64 ≠ Alg.nul := fun e => by rw [e] at ha; omega
    have hstep : ∀ w, Lang.stepDen Ew.add (S.toInt64, a.toInt64) w ↔ w = (S + a).toInt64 := fun w => by
      rw [Lang.stepDen_add_iff, UInt64.toInt64_add]
      exact ⟨fun h => h.2.2.2.2, fun h => ⟨hS, hA, by omega, by omega, h⟩⟩
    constructor
    · rintro ⟨u, hu, hs⟩; rw [(ih1 u).1 ((hL u).2 hu)] at hs; exact (hstep w).1 hs
    · intro e; exact ⟨_, (hL _).1 ((ih1 _).2 rfl), (hstep w).2 e⟩

/-- The `or` of words is at least each of them and its seed. -/
theorem _root_.Rel.foldl_or_ge : ∀ (L : List UInt64) (z : UInt64), z.toNat ≤ (L.foldl (· ||| ·) z).toNat ∧
    ∀ a ∈ L, a.toNat ≤ (L.foldl (· ||| ·) z).toNat
  | [], z => ⟨le_rfl, by simp⟩
  | a :: L, z => by
    obtain ⟨h1, h2⟩ := foldl_or_ge L (z ||| a)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [UInt64.toNat_or] at h1
    exact ⟨le_trans Nat.left_le_or h1, le_trans Nat.right_le_or h1, h2⟩

/-- **`sumFits` bounds every word**: its one-segment `kscan .or` of the magnitudes (`abs` on load, `runScanChain_ok`
with one run) ends at their `or` `B` (`kscan_ends`, `raw_kscanChain`), at least each magnitude, and `n · B < 2^63`. -/
theorem sumFits_ok {n : USize} {x : Enc} (h : Tab.sumFits n x = .ok true) :
    ∃ B, n.toNat * B < 2 ^ 63 ∧ ∀ q < n.toNat, ((Enc.raw .i64 n x)[q]?.getD 0).toInt64.toInt.natAbs ≤ B := by
  unfold Tab.sumFits at h
  simp only [Bind.bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨⟨o1, o⟩, hk, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq, decide_eq_true_eq] at h
  obtain ⟨r, h0⟩ := kscan_ends_ok hk
  have hs : kscanStream .or [(n, z), (n, x)] [(.abs, 0)] [] = false := kscanStream_ne (by decide) _ _ _
  have ho := (kscan_ends (w := 8) rfl hs (Or.inl rfl) h0 hk).1
  simp only at ho; subst ho
  obtain ⟨-, -, -, -, -, -, out₀, out, hos, hp, he, hb, -⟩ :=
    raw_kscanChain .or false .i64 .i64 8 rfl n (some z) _ _ _ r hs (Or.inl rfl) h0
  have hab : ∀ a, chain [(.abs, 0)] a = .ok (if a.toInt64 < 0 then 0 - a else a) := fun _ => rfl
  have hrows := (runScanChain_ok (Kk := fun _ : Nat => ()) (pf := id) (op := .or) (fn := (· ||| ·)) (fun _ _ => rfl)
    (by decide) (w := 8) rfl (fun _ _ _ _ _ _ _ => rfl) hab (fun _ => rfl) (fun i hi0 hi => ?_) (z := 0)
    (fun i hi => ?_) hs h0).2
  rotate_left
  · rw [colConst_u1 hz i hi]
    exact ⟨fun _ hm => (((firsts_spec (fun _ : Nat => ()) n.toNat).2.1 i).1 hm).2 0 hi0 rfl, fun _ => rfl⟩
  · rw [colConst_raw hz, Array.getElem?_replicate, if_pos hi]; rfl
  refine ⟨(r.2.getD 0).toNat, h, fun q hq => ?_⟩
  have hn0 : 0 < n.toNat := by omega
  have hl := hrows (n.toNat - 1) (by omega)
  have hfl : ((List.range (n.toNat - 1 + 1)).filter fun p => Verify.groupOf (fun _ : Nat => ()) n.toNat p =
      Verify.groupOf (fun _ : Nat => ()) n.toNat (n.toNat - 1)) = List.range n.toNat := by
    rw [Nat.sub_add_cancel hn0]
    exact List.filter_eq_self.2 fun p hp => by
      rw [decide_eq_true_eq, Verify.groupOf_iff (List.mem_range.1 hp) (by omega)]
  rw [hfl] at hl
  simp only [Bool.false_eq_true, ↓reduceIte, id, if_neg (show QAtomicType.i64 ≠ .u1 by decide), Nat.reduceMul, ofNat_toNat_mod64] at he hb hl
  have hlast : r.2.getD 0 = (Enc.raw .i64 n r.1)[n.toNat - 1]?.getD 0 := by
    obtain ⟨hps, -⟩ := Kernel.chainAll_ok hp
    rw [hb, he, Array.getElem?_map, Array.back?, hps, hos]
  rw [hlast, hl]
  have hq' := (foldl_or_ge ((List.range n.toNat).map fun q => if ((Enc.raw .i64 n x)[q]?.getD 0).toInt64 < 0 then
    0 - (Enc.raw .i64 n x)[q]?.getD 0 else (Enc.raw .i64 n x)[q]?.getD 0) 0).2 _
    (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩)
  rw [Int64.natAbs_word] at hq'
  exact hq'

/-- **One column's sum per run** (`runSum`): over the runs of `kseen`'s key (`seenSeg`, last rows `e`) each keep word is
`0` or `1`, and over the rows `L` of run `r` the sum of `x` exists exactly when keep word `r` is set, and is row `r` of
`Z`. Fast branch: `sumFits_ok` bounds every partial sum (`sumDen_fits`), so the run's `groupFold` total is the sum;
else `sumTail`'s prefix at the run's last row and its bad words carried there (`sumTail_fold`). -/
theorem runSum_ok {u : QAtomicType} {n : USize} {es : List (AscKey × Enc)} {k : Nat} {g f seg e keep : Enc}
    {x : Arr u n} {Z : Arr u k.toUSize} (hks : kseen n es = .ok (k, g, f)) (hseg : seenSeg n f k.toUSize = .ok seg)
    (hen : hasNul e = false) (hER : ∀ r < k, ((Enc.raw .i64 k.toUSize e)[r]?.getD 0).toNat =
      (firstsOf (seenKey n es) n.toNat)[r + 1]?.getD n.toNat - 1)
    (h : runSum u n k.toUSize seg e x = .ok (Z, keep)) :
    (∀ r < k.toUSize.toNat, (Enc.raw .i64 k.toUSize keep)[r]?.getD 0 = 0 ∨ (Enc.raw .i64 k.toUSize keep)[r]?.getD 0 = 1) ∧
    ∀ r (hr : r < (firstsOf (seenKey n es) n.toNat).length) (hrK : r < k.toUSize.toNat) (L : List (Fin n.toNat)),
      L.map (·.1) = List.range' (firstsOf (seenKey n es) n.toNat)[r]
        ((firstsOf (seenKey n es) n.toNat)[r + 1]?.getD n.toNat - (firstsOf (seenKey n es) n.toNat)[r]) →
      ∀ w, Lang.sumAt (.atom u) (L.map x.get) w ↔ (Enc.raw .i64 k.toUSize keep)[r]?.getD 0 ≠ 0 ∧ w = Z.get ⟨r, hrK⟩ := by
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := n.toNat_lt_size
  obtain ⟨hkF, hg, -⟩ := kseen_ok hks
  have hrun := kseen_runs hks
  have hsu := seenSeg_ok hks hseg
  have fs := firsts_spec (seenKey n es) n.toNat
  set F := firstsOf (seenKey n es) n.toNat with hFd
  have hkn : k ≤ n.toNat := by
    rw [hkF, hFd]; unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hFn : ∀ p ∈ F, p < n.toNat := fun p hp => firsts_lt _ _ hp
  -- run `r` is the interval `[F[r], E r)`, `E r` the next run's first row
  have hE : ∀ r (hr : r < F.length), F[r] < F[r + 1]?.getD n.toNat ∧ F[r + 1]?.getD n.toNat ≤ n.toNat := fun r hr => by
    cases h1 : F[r + 1]? with
    | none => exact ⟨hFn _ (List.getElem_mem hr), le_rfl⟩
    | some w =>
      obtain ⟨hw, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      exact ⟨List.pairwise_iff_getElem.1 fs.1 r (r + 1) hr hw (by omega), (hFn _ (List.getElem_mem hw)).le⟩
  have hgrp : ∀ r (hr : r < F.length) q, q < n.toNat →
      (groupOf (seenKey n es) n.toNat q = r ↔ F[r] ≤ q ∧ q < F[r + 1]?.getD n.toNat) := fun r hr q hq => by
    conv_lhs => rw [← fs.2.2.2.1 r hr]
    rw [groupOf_iff hq (hFn _ (List.getElem_mem hr))]
    exact runs_interval hrun hr hq
  unfold runSum at h
  simp only [Bind.bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨fits, hfits, h⟩ := h
  cases fits
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨W, bad⟩, hst, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨R, R2⟩, hr2, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨bE, hbE, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨Z0, hZ0, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨nb, hnb, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    dsimp only at hr2 hbE hZ0
    obtain ⟨hu, hF⟩ := sumTail_fold hrun hsu hst
    have hB := (runScan_ok (op := .or) (fn := (· ||| ·)) (fun _ _ => rfl) (by decide) hrun hsu hz
      (Verify.kscanStream_ne (by decide) _ _ _) hr2).2
    have hRn := (Verify.kscan_closed (fun h' => by rw [Verify.kscanStream_ne (by decide)] at h'; cases h')
      (Or.inl rfl) hr2).2.2
    -- the carried bad word at row `t`: 0 or 1, and 0 exactly when no step of its run up to `t` was bad
    have hBR : ∀ t < n.toNat, ((Enc.raw .i64 n R)[t]?.getD 0 = 0 ∨ (Enc.raw .i64 n R)[t]?.getD 0 = 1) ∧
        ((Enc.raw .i64 n R)[t]?.getD 0 = 0 ↔ ∀ q ∈ (List.range (t + 1)).filter (fun q =>
          Verify.groupOf (seenKey n es) n.toNat q = Verify.groupOf (seenKey n es) n.toNat t),
          (Enc.raw .i64 n bad)[q]?.getD 0 = 0) := fun t ht => by
      rw [hB t ht]
      have := foldl_or01 (((List.range (t + 1)).filter (fun q =>
          Verify.groupOf (seenKey n es) n.toNat q = Verify.groupOf (seenKey n es) n.toNat t)).map
          ((Enc.raw .i64 n bad)[·]?.getD 0)) 0 (Or.inl rfl) (fun y hy => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        simp only [List.mem_filter, List.mem_range] at hq
        exact (hF q (by omega)).1)
      exact ⟨this.1, this.2.trans ((and_iff_right rfl).trans List.forall_mem_map)⟩
    have hNB : ∀ r < k.toUSize.toNat, (Enc.raw .i64 k.toUSize nb)[r]?.getD 0 =
        (Enc.raw .i64 k.toUSize bE)[r]?.getD 0 ^^^ 1 := fun r hr' => by
      have := (colMap_raw hnb).2.2.2 r hr'
      simp only [Op.eval, Except.ok.injEq] at this; exact this.symm
    have hbEw := kgather_word hbE hRn
    have hord : u.ordNum.isSome := by rcases hu with rfl | rfl | rfl <;> decide
    refine ⟨fun i hi => ?_, fun r hr hrK L hL w => ?_⟩
    · rw [hNB i hi]
      obtain ⟨hl, hbr⟩ := hbEw i hi
      rcases (hBR _ hl).1 with e | e <;> rw [hbr, e] <;> decide
    obtain ⟨h1, h2⟩ := hE r hr
    have hLx : L.map x.get = (List.range' F[r] (F[r + 1]?.getD n.toNat - F[r])).map fun q =>
        QAtomicType.ofBits u ((Enc.raw u n x.enc)[q]?.getD 0) := by
      rw [← hL, List.map_map]; exact List.map_congr_left fun i _ => Arr.get_word x hord i
    have hfilt : (List.range (F[r + 1]?.getD n.toNat - 1 + 1)).filter (fun q =>
        groupOf (seenKey n es) n.toNat q = groupOf (seenKey n es) n.toNat (F[r + 1]?.getD n.toNat - 1)) =
        List.range' F[r] (F[r + 1]?.getD n.toNat - F[r]) := by
      have hl := (hgrp r hr (F[r + 1]?.getD n.toNat - 1) (by omega)).2 ⟨by omega, by omega⟩
      refine filter_range_Ico (a := F[r]) (b := F[r + 1]?.getD n.toNat) (by omega) (by omega) _ fun q hq => ?_
      rw [hl, decide_eq_decide]; exact hgrp r hr q (by omega)
    have hKN : (Enc.raw .i64 k.toUSize nb)[r]?.getD 0 ≠ 0 ↔
        ∀ q ∈ List.range' F[r] (F[r + 1]?.getD n.toNat - F[r]), (Enc.raw .i64 n bad)[q]?.getD 0 = 0 := by
      obtain ⟨-, hbr⟩ := hbEw r hrK
      rw [hER r (by omega)] at hbr
      rw [hNB r hrK, hbr]
      have hb := hBR (F[r + 1]?.getD n.toNat - 1) (by omega)
      rw [hfilt] at hb
      have hx1 : (Enc.raw .i64 n R)[F[r + 1]?.getD n.toNat - 1]?.getD 0 ^^^ 1 ≠ 0 ↔
          (Enc.raw .i64 n R)[F[r + 1]?.getD n.toNat - 1]?.getD 0 = 0 := by
        rcases hb.1 with e | e <;> rw [e] <;> decide
      rw [hx1, hb.2]
    obtain ⟨i2, ei2, hz1⟩ := Arr.gather_row W hZ0 ⟨r, hrK⟩
    have hlt : F[r + 1]?.getD n.toNat - 1 < n.toNat := by omega
    have hz2 : Z0.get ⟨r, hrK⟩ = W.get ⟨F[r + 1]?.getD n.toNat - 1, hlt⟩ := by
      rw [hz1]; congr 1; exact Fin.ext (by rw [← ei2, hER r (by omega)])
    have := (hF (F[r + 1]?.getD n.toNat - 1) (by omega)).2 w
    rw [hfilt] at this
    rw [hLx, show Lang.sumAt (.atom u) = Lang.sumDen u from rfl, this, hKN, hz2]
  · simp only [↓reduceIte] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨t, ht, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨Z0, hZ0, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨c1, hc1, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    by_cases hu : u = .i64
    swap
    · simp [hu, pure, Except.pure] at hfits
    subst hu
    rw [if_pos rfl] at hfits
    obtain ⟨B, hB, hBq⟩ := sumFits_ok hfits
    have hc := colConst_raw hc1
    obtain ⟨-, -, hgf⟩ := groupFold_ok (op := .add) (fn := (· + ·)) (fun _ _ => rfl) hks hseg ht
    have hgr : Enc.raw .i64 n g = Array.ofFn (n := n.toNat) fun i => (groupOf (seenKey n es) n.toNat i.1).toUInt64 := by
      rw [hg]; exact (wordsFoR_closed _ (by simp)).2.1
    have hgs : (Enc.raw .i64 n g).size = n.toNat := by rw [hgr]; simp
    have hgv : ∀ q < n.toNat, ((Enc.raw .i64 n g)[q]?.getD 0).toNat = groupOf (seenKey n es) n.toNat q := fun q hq => by
      obtain ⟨hgl, -⟩ := fs.2.2.2.2.2 q hq
      rw [hgr, Array.getElem?_ofFn, dif_pos hq, Option.getD_some]; simp; omega
    refine ⟨fun i hi => by rw [hc, Array.getElem?_replicate, if_pos hi]; simp, fun r hr hrK L hL w => ?_⟩
    obtain ⟨h1, h2⟩ := hE r hr
    have hrng : (List.range (Enc.raw .i64 n g).size).filter (fun q => ((Enc.raw .i64 n g)[q]?.getD 0).toNat = r) =
        List.range' F[r] (F[r + 1]?.getD n.toNat - F[r]) := by
      rw [hgs]; refine filter_range_Ico (a := F[r]) (by omega) h2 _ fun q hq => ?_
      rw [decide_eq_decide, hgv q hq]; exact hgrp r hr q hq
    have hZr := (colMap_raw (colArr_ok hZ0)).2.2.2 r hrK
    simp only [Op.eval, Except.ok.injEq, UInt64.or_self] at hZr
    have hsd := Lang.sumDen_fits (B := B)
      ((List.range' F[r] (F[r + 1]?.getD n.toNat - F[r])).map ((Enc.raw .i64 n x.enc)[·]?.getD 0))
      (fun a ha => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha; rw [List.mem_range'_1] at hq; exact hBq q (by omega))
      (by simp only [List.length_map, List.length_range']; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hB)
    have hLx : L.map x.get = ((List.range' F[r] (F[r + 1]?.getD n.toNat - F[r])).map
        ((Enc.raw .i64 n x.enc)[·]?.getD 0)).map (QAtomicType.ofBits .i64) := by
      rw [← hL, List.map_map, List.map_map]; exact List.map_congr_left fun i _ => Arr.get_i64 x i
    rw [hLx, show Lang.sumAt (.atom .i64) = Lang.sumDen .i64 from rfl, hsd.1 w, Arr.get_i64, ← hZr, hgf r hrK, hrng,
      hc, Array.getElem?_replicate, if_pos hrK]
    simp

open scoped Rel.Core.Rel in
/-- **A tuple of columns' sums per run** (`runSums`): `runSum_ok` per atom; at a product each component's sum
(`Lang.sumAt`'s `rpair`), kept where both are (`and` of `0`/`1` words). -/
theorem runSums_ok {n : USize} {es : List (AscKey × Enc)} {k : Nat} {g f seg e : Enc}
    (hks : kseen n es = .ok (k, g, f)) (hseg : seenSeg n f k.toUSize = .ok seg) (hen : hasNul e = false)
    (hER : ∀ r < k, ((Enc.raw .i64 k.toUSize e)[r]?.getD 0).toNat =
      (firstsOf (seenKey n es) n.toNat)[r + 1]?.getD n.toNat - 1) :
    ∀ (D : Obj) {x : Vals D n} {Z : Vals D k.toUSize} {keep : Enc}, runSums D n k.toUSize seg e x = .ok (Z, keep) →
    Vals.WF Z ∧ (∀ r < k.toUSize.toNat,
      (Enc.raw .i64 k.toUSize keep)[r]?.getD 0 = 0 ∨ (Enc.raw .i64 k.toUSize keep)[r]?.getD 0 = 1) ∧
    ∀ r (hr : r < (firstsOf (seenKey n es) n.toNat).length) (hrK : r < k.toUSize.toNat) (L : List (Fin n.toNat)),
      L.map (·.1) = List.range' (firstsOf (seenKey n es) n.toNat)[r]
        ((firstsOf (seenKey n es) n.toNat)[r + 1]?.getD n.toNat - (firstsOf (seenKey n es) n.toNat)[r]) →
      ∀ w, Lang.sumAt D (L.map (ValsB.row x)) w ↔
        (Enc.raw .i64 k.toUSize keep)[r]?.getD 0 ≠ 0 ∧ w = ValsB.row Z ⟨r, hrK⟩
  | .atom u, x, Z, keep, h => by
    obtain ⟨h1, h2⟩ := runSum_ok hks hseg hen hER h
    refine ⟨trivial, h1, fun r hr hrK L hL w => ?_⟩
    rw [Vals.row_atom, show L.map (ValsB.row (o := false) (A := .atom u) x) = L.map x.get from
      List.map_congr_left fun i _ => Vals.row_atom x i]
    exact h2 r hr hrK L hL w
  | .prod A B, x, Z, keep, h => by
    simp only [runSums, Bind.bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨a, ka⟩, ha, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨⟨b, kb⟩, hb, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨kk, hkk, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨wa, a01, ia⟩ := runSums_ok hks hseg hen hER A ha
    obtain ⟨wb, b01, ib⟩ := runSums_ok hks hseg hen hER B hb
    have hand : ∀ r < k.toUSize.toNat, (Enc.raw .i64 k.toUSize kk)[r]?.getD 0 =
        (Enc.raw .i64 k.toUSize ka)[r]?.getD 0 &&& (Enc.raw .i64 k.toUSize kb)[r]?.getD 0 := fun r hr => by
      have := (colMap_raw hkk).2.2.2 r hr
      simp only [Op.eval, Except.ok.injEq] at this; exact this.symm
    have hgph : ∀ {P E : Obj} {γ : Type} (fn : P.El → E.El) (S : _root_.Rel (Obj.El (.arr E)) γ) (ys : List P.El)
        (v : γ), (Lang.mapDen (Core.Rel.graph fn) ≫ S) ys v ↔ S (ys.map fn) v := fun fn S ys v =>
by
      have hm : ∀ zs, Lang.mapDen (Core.Rel.graph fn) ys zs ↔ zs = ys.map fn := fun zs => by
        rw [Lang.mapDen_iff]
        constructor
        · rintro ⟨hl, hall⟩
          exact List.ext_getElem (by simp [hl]) fun t h1 _ => by
            rw [List.getElem_map]; exact hall t (by simpa [hl] using h1) h1
        · rintro rfl
          exact ⟨by simp, fun t _ _ => by simp [Core.Rel.graph]⟩
      exact ⟨fun ⟨zs, h1, h2⟩ => by rwa [(hm zs).1 h1] at h2, fun h => ⟨_, (hm _).2 rfl, h⟩⟩
    refine ⟨⟨wa, wb⟩, fun r hr => ?_, fun r hr hrK L hL w => ?_⟩
    · rw [hand r hr]
      rcases a01 r hr with e1 | e1 <;> rcases b01 r hr with e2 | e2 <;> rw [e1, e2] <;> decide
    obtain ⟨w1, w2⟩ := w
    show (Lang.mapDen (A := .prod A B) (Core.Rel.graph Prod.fst) ≫ Lang.sumAt A) _ w1 ∧
      (Lang.mapDen (A := .prod A B) (Core.Rel.graph Prod.snd) ≫ Lang.sumAt B) _ w2 ↔ _
    rw [hgph, hgph, List.map_map, List.map_map,
      show (Prod.fst ∘ ValsB.row (o := false) (A := .prod A B) x) = ValsB.row x.1 from rfl,
      show (Prod.snd ∘ ValsB.row (o := false) (A := .prod A B) x) = ValsB.row x.2 from rfl,
      ia r hr hrK L hL, ib r hr hrK L hL, hand r hrK,
      show ValsB.row (o := false) (A := .prod A B) (a, b) ⟨r, hrK⟩ = (ValsB.row a ⟨r, hrK⟩, ValsB.row b ⟨r, hrK⟩) from rfl,
      Prod.mk.injEq]
    rcases a01 r hrK with e1 | e1 <;> rcases b01 r hrK with e2 | e2 <;> rw [e1, e2] <;> simp
  | .arr _, _, _, _, h | .sum _ _, _, _, _, h | .one, _, _, _, h | .fix _, _, _, _, h | .set _, _, _, _, h
  | .nonEmpty _, _, _, _, h | .vec _ _, _, _, _, h | .bag _, _, _, _, h => by cases h

open scoped Rel.Core.Rel in
/-- **`sumBy` on runs denotes `sumByDen`**: group `r`'s list is its interval of positions (`byRuns_iff`), over whose
rows of `v` `runSums` sums each column (`runSums_ok`); the group is kept exactly when every component's sum exists. -/
theorem sumByRuns_holds {C D : Obj} {c : Tab .long C} {v : Tab .long D} {k : Nat}
    {f e : Enc} {t : Tab .long (.prod C D)} (h : c.runsBy v = .ok (some (k, f, e)))
    (hs : c.sumByRuns v k f e = .ok t) (wc : c.WF) : t.WF ∧ rep t = Lang.sumByDen c.Holds v.Holds := by
  obtain ⟨vn, vkey, vval⟩ := v
  obtain ⟨hvn, hr, hk0, hvk, he⟩ := runsBy_ok h
  dsimp only at hvn hvk; subst hvn
  unfold sumByRuns at hs
  simp only [bind] at hs
  rw [Except.bind_eq_ok'] at hs; obtain ⟨seg, hseg, hs⟩ := hs
  rw [Except.bind_eq_ok'] at hs; obtain ⟨⟨Z, keep⟩, hZ, hs⟩ := hs
  rw [Except.bind_eq_ok'] at hs; obtain ⟨⟨M, sel⟩, hsel, hs⟩ := hs
  rw [Except.bind_eq_ok'] at hs; obtain ⟨P, hP, hs⟩ := hs
  rw [Except.bind_eq_ok'] at hs; obtain ⟨P', hP', hs⟩ := hs
  rw [Except.bind_eq_ok'] at hs; obtain ⟨y0, hy0, hs⟩ := hs
  rw [Except.bind_eq_ok'] at hs; obtain ⟨y, hy, hs⟩ := hs
  rw [Except.bind_eq_ok'] at hs; obtain ⟨Z', hZ', hs⟩ := hs
  simp only [pure, Except.pure, Except.ok.injEq] at hs
  subst hs
  obtain ⟨es, g', hes, hks, hkF, hrf, hfn, hn, hkey, hK, hrun⟩ := runsOf_spec hr wc hy0
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := c.n.toNat_lt_size
  have hkn : (firstsOf (seenKey c.n es) c.n.toNat).length ≤ c.n.toNat := by
    unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hFn : ∀ p ∈ firstsOf (seenKey c.n es) c.n.toNat, p < c.n.toNat := fun p hp => firsts_lt _ _ hp
  have hsort := (firsts_spec (seenKey c.n es) c.n.toNat).1
  have hkU : k.toUSize.toNat = k := USize.toNat_ofNat_of_lt' (by omega)
  obtain ⟨hen, hER⟩ := runs_end he hfn hkU hkF hk0 hrf hFn hsort hn
  obtain ⟨wZ, k01, hsum⟩ := runSums_ok hks hseg hen hER D hZ
  refine ⟨⟨trivial, Vals.gather_wf hy (Vals.gather_wf hy0 wc.2), Vals.gather_wf hZ' wZ⟩, ?_⟩
  have hk2 : ∀ i < k.toUSize.toNat, (Enc.raw .i64 k.toUSize keep)[i]?.getD 0 < 2 := fun i hi => by
    rcases k01 i hi with e | e <;> rw [e] <;> decide
  have hM := whereCol_mem hsel hk2
  funext j q
  obtain ⟨b, w⟩ := q
  apply propext
  refine Iff.trans ?_ (byRuns_iff hr wc hP hy0 hkF hrf hn hkey hK hrun
    (Lang.mapDen (⟨c.n, vkey, vval⟩ : Tab .long D).Holds ≫ Lang.sumAt D) j b w).symm
  generalize firstsOf (seenKey c.n es) c.n.toNat = F at hkF hrf hFn hsort hkn hER hsum ⊢
  subst hkF
  have hKU : F.length.toUSize.toNat = F.length := USize.toNat_ofNat_of_lt' (by omega)
  have hyr := runs_row hy0 rfl hKU hrf hFn
  obtain ⟨E, hEd⟩ : ∃ E : Nat → Nat, ∀ r, F[r + 1]?.getD c.n.toNat = E r := ⟨_, fun _ => rfl⟩
  simp only [hEd] at hER hsum ⊢
  have hE : ∀ r (hr : r < F.length), F[r] < E r ∧ E r ≤ c.n.toNat := fun r hr => by
    rw [← hEd]
    cases h1 : F[r + 1]? with
    | none => exact ⟨hFn _ (List.getElem_mem hr), le_rfl⟩
    | some w =>
      obtain ⟨hw, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      exact ⟨List.pairwise_iff_getElem.1 hsort r (r + 1) hr hw (by omega), (hFn _ (List.getElem_mem hw)).le⟩
  have hof : ∀ a < 2 ^ 63, (Int64.ofNat a).toInt = a := fun a h => Int64.toInt_ofNat_of_lt h
  have hinj : ∀ a c, a < 2 ^ 63 → c < 2 ^ 63 → Int64.ofNat a = Int64.ofNat c → a = c := fun a c ha hc e => by
    have := congrArg Int64.toInt e; rw [hof a ha, hof c hc] at this; exact_mod_cast this
  have hPr : ∀ r : Fin F.length.toUSize.toNat, ValsB.row (o := false) (A := .long) P r = Int64.ofNat r.1 := fun r =>
    Int64.toInt_inj.1 (by rw [Arr.pos_row_toInt hP (by omega) r, hof _ (by omega)])
  have hvkey : ∀ i : Fin c.n.toNat, vkey.row i = Int64.ofNat i.1 := fun i =>
    Int64.toInt_inj.1 (by rw [keysArePos_pos hvk hn i, hof _ (by omega)])
  -- `v` at position `q` is its row `q`
  have hmapV : ∀ q (hq : q < c.n.toNat) yv, (⟨c.n, vkey, vval⟩ : Tab .long D).Holds (Int64.ofNat q) yv ↔
      yv = vval.row ⟨q, hq⟩ := fun q hq yv => by
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hvkey] at hi
      have hi2 := i.2; dsimp only at hi2
      exact congrArg _ (Fin.ext (hinj _ _ (by omega) (by dsimp only; omega) hi))
    · rintro rfl
      exact ⟨⟨q, hq⟩, hvkey _, rfl⟩
  -- group `r`'s values: `v`'s rows on its interval, summed by `runSums`
  have hsumR : ∀ r (hr : r < F.length) w, (Lang.mapDen (⟨c.n, vkey, vval⟩ : Tab .long D).Holds ≫ Lang.sumAt D)
      ((List.range' F[r] (E r - F[r])).map Int64.ofNat) w ↔
      (Enc.raw .i64 F.length.toUSize keep)[r]?.getD 0 ≠ 0 ∧ w = ValsB.row Z ⟨r, by omega⟩ := fun r hr w => by
    obtain ⟨h1, h2⟩ := hE r hr
    have hLn : ∀ q ∈ List.range' F[r] (E r - F[r]), q < c.n.toNat := fun q hq => by
      rw [List.mem_range'_1] at hq; omega
    have hL : ((List.range' F[r] (E r - F[r])).pmap Fin.mk hLn).map (·.1) = List.range' F[r] (E r - F[r]) := by
      rw [List.map_pmap]; exact List.pmap_eq_self.2 fun _ _ => rfl
    have hmapL : ∀ ys, Lang.mapDen (⟨c.n, vkey, vval⟩ : Tab .long D).Holds
        ((List.range' F[r] (E r - F[r])).map Int64.ofNat) ys ↔
        ys = ((List.range' F[r] (E r - F[r])).pmap Fin.mk hLn).map vval.row := fun ys => by
      rw [Lang.mapDen_iff]
      constructor
      · rintro ⟨hl, hall⟩
        simp only [List.length_map] at hl
        apply List.ext_getElem (by simp [hl])
        intro t ht ht'
        have ht0 : t < E r - F[r] := by simpa using ht'
        have := hall t (by simp; omega) (by omega)
        simp only [List.getElem_map, List.getElem_range', List.getElem_pmap] at this ⊢
        exact (hmapV _ (by omega) _).1 this
      · rintro rfl
        refine ⟨by simp, fun t ht ht' => ?_⟩
        have ht0 : t < E r - F[r] := by simpa using ht
        simp only [List.getElem_map, List.getElem_range', List.getElem_pmap]
        exact (hmapV _ (by omega) _).2 rfl
    rw [← hsum r hr (by omega) _ hL w]
    constructor
    · rintro ⟨ys, h3, h4⟩; rw [hmapL] at h3; subst h3; exact h4
    · intro h4; exact ⟨_, (hmapL _).2 rfl, h4⟩
  -- row `s` of the result: group `r = sel[s]`
  have hrow : ∀ s : Fin M.toNat, ∃ r, ∃ hr : r < F.length, ((Enc.raw .i64 M sel)[s.1]?.getD 0).toNat = r ∧
      ValsB.row (o := false) (A := .long) P' s = Int64.ofNat r ∧
      (∃ i : Fin c.n.toNat, i.1 = F[r] ∧ ValsB.row y s = c.val.row i) ∧
      ValsB.row Z' s = ValsB.row Z ⟨r, by omega⟩ := fun s => by
    obtain ⟨i, ei, hg⟩ := Arr.gather_row P hP' s
    have hr : i.1 < F.length := by have := i.2; omega
    obtain ⟨i0, ei0, hy1⟩ := ValsB.gather_row y0 hy s
    obtain ⟨i1, ei1, hy2⟩ := hyr i0
    obtain ⟨i2, ei2, hz1⟩ := ValsB.gather_row Z hZ' s
    have hi0 : i0.1 = i.1 := by rw [← ei0, ei]
    refine ⟨i.1, hr, ei, (Vals.row_atom P' s).trans (hg.trans ((Vals.row_atom P i).symm.trans (hPr i))),
      ⟨i1, by rw [ei1]; simp only [hi0], hy1.trans hy2⟩, hz1.trans ?_⟩
    congr 1; apply Fin.ext; rw [← ei2, ei]
  show (∃ s, ValsB.row (o := false) (A := .long) P' s = j ∧ (ValsB.row y s, ValsB.row Z' s) = (b, w)) ↔ _
  constructor
  · rintro ⟨s, hj, hq⟩
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨r, hr, es', hP1, ⟨i, hi, hyi⟩, hZ1⟩ := hrow s
    have hk := (hM r).1 ⟨s.1, s.2, es'⟩
    refine ⟨r, hr, hj ▸ hP1, ⟨i, hi, hyi.symm⟩, (hsumR r hr _).2 ⟨hk.2, hZ1⟩⟩
  · rintro ⟨r, hr, rfl, ⟨i, hi, hb⟩, hsum⟩
    obtain ⟨hk, rfl⟩ := (hsumR r hr w).1 hsum
    obtain ⟨s, hs, hsr⟩ := (hM r).2 ⟨by omega, hk⟩
    obtain ⟨r', hr', es', hP1, ⟨i', hi', hyi⟩, hZ1⟩ := hrow ⟨s, hs⟩
    have : r' = r := by rw [← es', hsr]
    subst this
    refine ⟨⟨s, hs⟩, hP1, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨hyi.trans ?_, hZ1⟩
    rw [show i' = i from Fin.ext (by rw [hi, hi'])]; exact hb

/-- **`sumBy c v` denotes `Lang.sumByDen`** and keeps `Tab.WF`: the runs branch (`sumByRuns_holds`) or the text
(`byText_holds` with `L(v)` then `sum`: `map_holds`, `sum_holds`). -/
theorem sumBy_holds {C D : Obj} {c : Tab .long C} {v : Tab .long D} {t : Tab .long (.prod C D)}
    (h : c.sumBy v = .ok t) (wc : c.WF) (wv : v.WF) : t.WF ∧ rep t = Lang.sumByDen c.Holds v.Holds := by
  have text : c.sumByText v = .ok t → t.WF ∧ rep t = Lang.sumByDen c.Holds v.Holds := fun h => by
    refine byText_holds (fun X U hU wX => ?_) h wc
    simp only [bind] at hU
    rw [Except.bind_eq_ok'] at hU; obtain ⟨Mt, hMt, hU⟩ := hU
    rw [Except.bind_eq_ok'] at hU; obtain ⟨S, hS, hU⟩ := hU
    have wM := map_wf hMt wv wX
    have wS := sum_wf hS wM.2
    refine ⟨comp_wf hU wM wS, fun xs w => ?_⟩
    rw [comp_holds hU wM wS]
    constructor
    · rintro ⟨ys, hm, hs⟩
      obtain ⟨hx, hl, hall⟩ := (Lang.Tab.map_holds hMt wv wX xs ys).1 hm
      exact ⟨hx, ys, (Lang.mapDen_iff _ _ _).2 ⟨hl, hall⟩, ((sum_holds hS wM.2 ys w).1 hs).2⟩
    · rintro ⟨hx, ys, hm, hs⟩
      obtain ⟨hl, hall⟩ := (Lang.mapDen_iff _ _ _).1 hm
      have hm' := (Lang.Tab.map_holds hMt wv wX xs ys).2 ⟨hx, hl, hall⟩
      obtain ⟨i, -, hi⟩ := id hm'
      exact ⟨ys, hm', (sum_holds hS wM.2 ys w).2 ⟨⟨i, hi⟩, hs⟩⟩
  unfold sumBy at h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨o, ho, h⟩ := h
  cases o with
  | some r => obtain ⟨k, f, e⟩ := r; exact sumByRuns_holds ho h wc
  | none => exact text h

/-- **`groups` on runs**: group `r` of `distinct(c)` beside the cell `[F[r], E r)` over the positions (`Arr.pos`), the
interval `byRuns_iff` reads at `𝟙`; the cell's bounds are the first rows gathered and the last rows plus one. -/
theorem groupsRuns_holds {C : Obj} {c : Tab .long C} {k : Nat} {f e : Enc}
    (h : c.runsBy c = .ok (some (k, f, e))) (wc : c.WF) {P : Arr .i64 k.toUSize}
    (hP : Arr.pos k.toUSize = .ok P) {y : Vals C k.toUSize} (hy : ValsB.gather k.toUSize f c.val = .ok y)
    {Q : Arr .i64 c.n} (hQ : Arr.pos c.n = .ok Q) {lo z : Vals .long k.toUSize} {hi : Arr .i64 k.toUSize}
    (hlo : ValsB.gather k.toUSize f (Q : Vals .long c.n) = .ok lo)
    (hz : ValsB.gather k.toUSize e (Q : Vals .long c.n) = .ok z) (hhi : Arr.shift 1 z = .ok hi) :
    @Vals.WF (.arr .long) k.toUSize ⟨c.n, lo, hi, Q⟩ ∧ ∀ (j : Obj.El .long) (q : (Obj.prod C (.arr .long)).El),
      (⟨k.toUSize, P, (y, ⟨c.n, lo, hi, Q⟩)⟩ : Tab .long (.prod C (.arr .long))).Holds j q ↔
        Lang.byDen c.Holds Eq j q := by
  obtain ⟨-, hr, hk0, -, he⟩ := runsBy_ok h
  obtain ⟨es, -, -, -, hkF, hrf, hfn, hn, hkey, hK, hrun⟩ := runsOf_spec hr wc hy
  have hiff := byRuns_iff hr wc hP hy hkF hrf hn hkey hK hrun (D := .arr .long) Eq
  have hU : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> omega
  have hnU := c.n.toNat_lt_size
  have hkn : (firstsOf (seenKey c.n es) c.n.toNat).length ≤ c.n.toNat := by
    unfold firstsOf; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hFn : ∀ p ∈ firstsOf (seenKey c.n es) c.n.toNat, p < c.n.toNat := fun p hp => firsts_lt _ _ hp
  have hsort := (firsts_spec (seenKey c.n es) c.n.toNat).1
  generalize firstsOf (seenKey c.n es) c.n.toNat = F at hkF hrf hFn hsort hkn hiff
  subst hkF
  have hKU : F.length.toUSize.toNat = F.length := USize.toNat_ofNat_of_lt' (by omega)
  have hyr := runs_row hy rfl hKU hrf hFn
  have hER := (runs_end he hfn hKU rfl hk0 hrf hFn hsort hn).2
  obtain ⟨E, hEd⟩ : ∃ E : Nat → Nat, ∀ r, F[r + 1]?.getD c.n.toNat = E r := ⟨_, fun _ => rfl⟩
  simp only [hEd] at hiff hER
  have hE : ∀ r (hr : r < F.length), F[r] < E r ∧ E r ≤ c.n.toNat := fun r hr => by
    rw [← hEd]
    cases h1 : F[r + 1]? with
    | none => exact ⟨hFn _ (List.getElem_mem hr), le_rfl⟩
    | some w =>
      obtain ⟨hw, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      exact ⟨List.pairwise_iff_getElem.1 hsort r (r + 1) hr hw (by omega), (hFn _ (List.getElem_mem hw)).le⟩
  have hof : ∀ a < 2 ^ 63, (Int64.ofNat a).toInt = a := fun a h => Int64.toInt_ofNat_of_lt h
  have hPr : ∀ r : Fin F.length.toUSize.toNat, ValsB.row (o := false) (A := .long) P r = Int64.ofNat r.1 := fun r =>
    Int64.toInt_inj.1 (by rw [Arr.pos_row_toInt hP (by omega) r, hof _ (by omega)])
  have hQr : ∀ i : Fin c.n.toNat, ValsB.row (o := false) (A := .long) Q i = Int64.ofNat i.1 := fun i =>
    Int64.toInt_inj.1 (by rw [Arr.pos_row_toInt hQ hn i, hof _ (by have := i.2; omega)])
  -- the cell bounds: `lo` row `r` is `F[r]` (the first rows), `hi` row `r` is `E r` (the last row plus one)
  have hlor : ∀ r : Fin F.length.toUSize.toNat, (ColB.get (o := false) lo r).toInt = (F[r.1]'(by omega) : Int) :=
    fun r => by
      obtain ⟨i, ei, hg⟩ := ValsB.gather_row (o := false) (A := .long) (n := c.n) Q hlo r
      have hr' : r.1 < F.length := by omega
      have hix : i.1 = F[r.1] := by
        rw [← ei, hrf]
        simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hr', Option.map_some,
          Option.getD_some]
        have := hFn _ (List.getElem_mem hr'); simp <;> omega
      show (ValsB.row (o := false) (A := .long) lo r).toInt = _
      rw [hg, hQr, hof _ (by have := i.2; omega), hix]
  have hhir : ∀ r : Fin F.length.toUSize.toNat, (ColB.get (o := false) hi r).toInt = (E r.1 : Int) := fun r => by
    obtain ⟨i, ei, hg⟩ := ValsB.gather_row (o := false) (A := .long) (n := c.n) Q hz r
    have hr' : r.1 < F.length := by omega
    obtain ⟨h1, h2⟩ := hE r.1 hr'
    have hix : i.1 = E r.1 - 1 := by rw [← ei]; exact hER r.1 hr'
    have hzr : (Arr.get (t := .i64) z r).toInt = ((E r.1 - 1 : Nat) : Int) := by
      show (ValsB.row (o := false) (A := .long) z r).toInt = _
      rw [hg, hQr, hof _ (by have := i.2; omega), hix]
    have h1u : (1 : UInt64).toNat = 1 := rfl
    have hs := Arr.shift_get hhi r (by rw [hzr]; omega) (by rw [hzr, h1u]; omega)
    show (Arr.get (t := .i64) hi r).toInt = _
    rw [hs, hzr, h1u]; omega
  have hb : ∀ r : Fin F.length.toUSize.toNat, 0 ≤ (ColB.get (o := false) lo r).toInt ∧
      (ColB.get (o := false) lo r).toInt ≤ (ColB.get (o := false) hi r).toInt ∧
      (ColB.get (o := false) hi r).toInt ≤ (c.n.toNat : Int) := fun r => by
    have hr' : r.1 < F.length := by omega
    obtain ⟨h1, h2⟩ := hE r.1 hr'
    rw [hlor, hhir]; omega
  have hcell : ∀ r : Fin F.length.toUSize.toNat,
      ValsB.row (o := false) (A := .arr .long) (⟨c.n, lo, hi, Q⟩ : Vals (.arr .long) F.length.toUSize) r =
        (List.range' (F[r.1]'(by omega)) (E r.1 - F[r.1]'(by omega))).map Int64.ofNat := fun r => by
    have hr' : r.1 < F.length := by omega
    obtain ⟨h1, h2⟩ := hE r.1 hr'
    have t1 : (ColB.get (o := false) lo r).toInt.toNat = F[r.1] := by rw [hlor]; simp
    have t2 : (ColB.get (o := false) hi r).toInt.toNat = E r.1 := by rw [hhir]; simp
    unfold ValsB.row
    apply List.ext_getElem?; intro m
    have e := sliceRows_getElem? (o := false) (n := F.length.toUSize) (m := c.n) lo hi r (ValsB.row (o := false) (A := .long) Q) (hb r) m
    rw [e, List.getElem?_map]
    by_cases hm : F[r.1]'hr' + m < E r.1
    · rw [dif_pos (by rw [t1, t2]; exact hm), List.getElem?_range', hQr]
      · simp [t1]
      · omega
    · rw [dif_neg (by rw [t1, t2]; exact hm)]
      simp; omega
  refine ⟨⟨trivial, trivial, fun r _ => hb r, trivial, ColB.valid_gathered (o := false) hlo, colMap_valid (colArr_ok hhi)⟩,
    fun j q => ?_⟩
  obtain ⟨b, w⟩ := q
  rw [hiff j b w]
  show (∃ s, ValsB.row (o := false) (A := .long) P s = j ∧ (ValsB.row y s,
    ValsB.row (o := false) (A := .arr .long) (⟨c.n, lo, hi, Q⟩ : Vals (.arr .long) F.length.toUSize) s) = (b, w)) ↔ _
  constructor
  · rintro ⟨s, hj, hq⟩
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    rw [hPr] at hj; subst hj
    have hr' : s.1 < F.length := by omega
    obtain ⟨i, hi', hyi⟩ := hyr s
    exact ⟨s.1, hr', rfl, ⟨i, hi', hyi.symm⟩, (hcell s).symm⟩
  · rintro ⟨r, hr, rfl, ⟨i, hi', hb'⟩, hw⟩
    let s : Fin F.length.toUSize.toNat := ⟨r, by omega⟩
    obtain ⟨i0, hi0, hyi⟩ := hyr s
    refine ⟨s, hPr s, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨hyi.trans ?_, (hcell s).trans hw⟩
    rw [show i0 = i from Fin.ext (by rw [hi0, hi'])]; exact hb'

/-- **`groups c` denotes `Lang.groupsDen`** and keeps `Tab.WF`: the runs branch (`groupsRuns_holds`) or the text
(`byText_holds`, `𝟙` as `idU`: `idU_holds`). -/
theorem groups_holds {C : Obj} {c : Tab .long C} {t : Tab .long (.prod C (.arr .long))} (h : c.groups = .ok t)
    (wc : c.WF) : t.WF ∧ rep t = Lang.groupsDen c.Holds := by
  unfold groups at h
  simp only [bind] at h
  rw [Except.bind_eq_ok'] at h; obtain ⟨o, ho, h⟩ := h
  cases o with
  | some r =>
    obtain ⟨k, f, e⟩ := r
    dsimp only at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨Q, hQ, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨P, hP, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨y, hy, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨lo, hlo, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨hi, hhi, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨wcell, hH⟩ := groupsRuns_holds ho wc hP hy hQ hlo hz hhi
    exact ⟨⟨trivial, Vals.gather_wf hy wc.2, wcell⟩, funext fun j => funext fun q => propext (hH j q)⟩
  | none =>
    dsimp only at h
    refine byText_holds (fun X U hU wX => ⟨Tab.idU_wf hU wX, fun xs w => ?_⟩) h wc
    rw [Tab.idU_holds hU wX]
    exact ⟨fun ⟨e, hx⟩ => ⟨hx, e⟩, fun ⟨hx, e⟩ => ⟨e, hx⟩⟩

end Tab

namespace Lang.GenK

/-- A row whose table is made from its two relations' whole tables (`ofRel2`) represents `Z` when `f` makes a table
of meaning `Z` from two of meanings `X`, `Y`, as `ofRel_sound` for one. -/
theorem ofRel2_sound {A B C D E F : Obj} {R : Rel A B} {S : Rel C D} {X : _root_.Rel A.El B.El}
    {Y : _root_.Rel C.El D.El} {f : Tab A B → Tab C D → Except String (Tab E F)} {Z : _root_.Rel E.El F.El}
    (hR : ∀ K, K.WF → R.Reps K X) (hS : ∀ K, K.WF → S.Reps K Y) (wR : R.Wf) (wS : S.Wf)
    (hf : ∀ r s t, f r s = .ok t → r.WF → s.WF → rep r = X → rep s = Y → rep t = Z) :
    ∀ K, K.WF → (GenK.ofRel2 A B C D E F R S f).Reps K Z :=
  lift2_sound (fun _ _ => Known.wf_empty) (fun _ _ => Known.wf_empty) hR hS wR wS fun _ r s t ht wr ws hr hs => by
    rw [hf r s t ht wr ws (agrees_empty hr).symm (agrees_empty hs).symm]; exact fun _ _ _ _ _ => Iff.rfl

end Lang.GenK

namespace Lang
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `distinctRow` at `ℕ ⟶ B` given `T : ℕ ⟶ B` means `distinctDen T`. -/
theorem Prim.den_distinctRow {B : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El B)) :
    Prim.den distinctRow .long B [⟨.long, B, T⟩] = distinctDen T := by
  have ho : distinctRow.objs .long B [(.long, B)] = some [.long, B] := by
    simp [Prim.objs, Option.orElse, distinctRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == distinctRow.sym) =
      some ⟨RowCode.distinct, fun σ => Sem.one (X := .long) (Y := σ₂ σ) distinctDen⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩

/-- `iascRow` at `ℕ ⟶ I` given `T : I ⟶ B` means `iascDen T`. -/
theorem Prim.den_iascRow {I B : Obj} (T : _root_.Rel (Obj.El I) (Obj.El B)) :
    Prim.den iascRow .long I [⟨I, B, T⟩] = iascDen T := by
  have ho : iascRow.objs .long I [(I, B)] = some [I, B, .long] := by
    simp [Prim.objs, Option.orElse, iascRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == iascRow.sym) =
      some ⟨RowCode.iasc, fun σ => Sem.one (X := σ₁ σ) (Y := σ₂ σ) iascDen⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩

/-- `lastByRow` at `ℕ ⟶ C × D` given `T : ℕ ⟶ C`, `V : ℕ ⟶ D` means `lastByDen T V`. -/
theorem Prim.den_lastByRow {C D : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El C))
    (V : _root_.Rel (Obj.El .long) (Obj.El D)) :
    Prim.den lastByRow .long (.prod C D) [⟨.long, C, T⟩, ⟨.long, D, V⟩] = lastByDen T V := by
  have ho : lastByRow.objs .long (.prod C D) [(.long, C), (.long, D)] = some [.long, C, D] := by
    simp [Prim.objs, Option.orElse, lastByRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == lastByRow.sym) = some ⟨RowCode.lastBy, fun σ =>
      Sem.two (X := .long) (Y := σ₂ σ) (X₂ := .long) (Y₂ := σ.getD 2 .long) lastByDen⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.two]; exact dif_pos ⟨rfl, rfl, rfl, rfl⟩

/-- `sumByRow` at `ℕ ⟶ C × D` given `T : ℕ ⟶ C`, `V : ℕ ⟶ D` means `sumByDen T V`. -/
theorem Prim.den_sumByRow {C D : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El C))
    (V : _root_.Rel (Obj.El .long) (Obj.El D)) :
    Prim.den sumByRow .long (.prod C D) [⟨.long, C, T⟩, ⟨.long, D, V⟩] = sumByDen T V := by
  have ho : sumByRow.objs .long (.prod C D) [(.long, C), (.long, D)] = some [.long, C, D] := by
    simp [Prim.objs, Option.orElse, sumByRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == sumByRow.sym) = some ⟨RowCode.sumBy, fun σ =>
      Sem.two (X := .long) (Y := σ₂ σ) (X₂ := .long) (Y₂ := σ.getD 2 .long) sumByDen⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.two]; exact dif_pos ⟨rfl, rfl, rfl, rfl⟩

/-- `groupsRow` at `ℕ ⟶ C × [ℕ]` given `T : ℕ ⟶ C` means `groupsDen T`. -/
theorem Prim.den_groupsRow {C : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El C)) :
    Prim.den groupsRow .long (.prod C (.arr .long)) [⟨.long, C, T⟩] = groupsDen T := by
  have ho : groupsRow.objs .long (.prod C (.arr .long)) [(.long, C)] = some [.long, C] := by
    simp [Prim.objs, Option.orElse, groupsRow, OExp.unify, Prim.vars, OExp.vars, List.eraseDups, List.eraseDupsBy,
      List.eraseDupsBy.loop, List.lookup]
  have hf : rowDens.find? (·.1.sym == groupsRow.sym) =
      some ⟨RowCode.groups, fun σ => Sem.one (X := .long) (Y := σ₂ σ) groupsDen⟩ := rfl
  unfold Prim.den; simp only [List.map_cons, List.map_nil]
  rw [hf, ho]; dsimp only; erw [dif_pos ⟨rfl, rfl⟩]
  simp only [Sem.one]; exact dif_pos ⟨rfl, rfl⟩

/-- **`distinctRow` means its definition's text** (`Rel.Programs.frameGroup.distinct`, the row's `prelude :=`):
`firstOcc(x) x = dom(x) asc(ran(agg(x°, at(0)))) x` through the rows `dom`, `asc`, `ran` it names, with
`agg(R, f) = dom(R) Λ(R) elems f` unfolded and `at(0)` the head. `at(0)` of `Λ(x°)` is the least position of each
value (`Tab.head_firsts`); its list exists as `Int64` is finite (`lamDen_total`). The step on to the elaborated
body is `asc`'s own: its text means the row under `Tm.ascDef_den`'s premises (`unfoldExemptions`). -/
theorem Prim.den_distinctRow_body {B : Obj} (T : _root_.Rel (Obj.El .long) (Obj.El B)) :
    Prim.den distinctRow .long B [⟨.long, B, T⟩] =
      Prim.den domRow .long .long [⟨.long, B, T⟩] ≫ Prim.den ascRow .long .long [⟨.long, .long,
        Prim.den ranRow .long .long [⟨B, .long, Prim.den domRow B B [⟨B, .long, flip T⟩] ≫ lamDen (flip T) ≫ flip elemsDen ≫
          elemsDen ≫ fun (l : List Int64) p => l[0]? = some p⟩]⟩] ≫ T := by
  rw [Prim.den_distinctRow, Prim.den_domRow, Prim.den_domRow, Prim.den_ranRow, Prim.den_ascRow, lamDen_elems_assoc]
  have hG : ∀ b p, ((𝟙 _ ⊓ flip T ≫ flip (flip T)) ≫ lamDen (flip T) ≫
      fun (l : List Int64) p => l[0]? = some p) b p ↔ T p b ∧ ∀ q, T q b → ¬ Obj.lt .long q p := by
    intro b p
    constructor
    · rintro ⟨_, ⟨rfl, -⟩, ys, hl, h0⟩
      obtain ⟨hs, hm⟩ := (lamDen_iff _ _ _).1 hl
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 h0
      exact (Tab.head_firsts hs (fun q => hm q) p).1 ⟨h, e.symm⟩
    · intro hp
      obtain ⟨ys, hys⟩ := lamDen_total (flip T) b ((List.finRange (2 ^ 64)).map fun i => (UInt64.ofFin i).toInt64)
        (fun q _ => List.mem_map.2 ⟨q.toUInt64.toFin, List.mem_finRange _, by simp⟩) (fun q r _ _ e => Obj.key_inj _ q r e)
      obtain ⟨hs, hm⟩ := (lamDen_iff _ _ _).1 hys
      obtain ⟨h, e⟩ := (Tab.head_firsts hs (fun q => hm q) p).2 hp
      exact ⟨b, ⟨rfl, p, hp.1, hp.1⟩, ys, hys, List.getElem?_eq_some_iff.2 ⟨h, e.symm⟩⟩
  generalize ((𝟙 _ ⊓ flip T ≫ flip (flip T)) ≫ lamDen (flip T) ≫ fun (l : List Int64) p => l[0]? = some p) = G at hG ⊢
  have hF : (fun p => ∃ c, (𝟙 _ ⊓ flip G ≫ flip (flip G)) p c) = firstsDen T := by
    funext p; apply propext
    simp only [Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
    constructor
    · rintro ⟨_, rfl, b, hb, -⟩; exact ⟨b, (hG b p).1 hb⟩
    · rintro ⟨b, hb⟩; exact ⟨p, rfl, b, (hG b p).2 hb, (hG b p).2 hb⟩
  rw [hF]
  funext j b; apply propext
  simp only [distinctDen, Relation.Comp, Pi.inf_apply, inf_Prop_eq, flip]
  constructor
  · rintro ⟨hj, p, ha, hpb⟩; exact ⟨j, ⟨rfl, hj.elim fun c hc => ⟨c, hc, hc⟩⟩, p, ha, hpb⟩
  · rintro ⟨_, ⟨rfl, c, hc, -⟩, p, ha, hpb⟩; exact ⟨⟨c, hc⟩, p, ha, hpb⟩
end Lang

end Rel
