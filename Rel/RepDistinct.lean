module

public import Rel.Run.Distinct
public import Rel.RepAsc
public import Rel.RepTabDiv
public import Rel.RepTabComp
public import Rel.RepStruct
public import Rel.RepWF
public import Rel.Lang.Laws.Eunion
public import Rel.RepTreeMap
public import Rel.Lang.DfnLaw
public import Rel.Lang.Laws.Elems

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

open scoped Rel.Core.Rel in
/-- **`last` of `Λ(G)` is `G`'s greatest image**: `dom(G) Λ(G) unsnoc π₂ V` relates `j` to `V` of the `p` with `G j p` and
no image above it; the ascending list exists as `Int64` is finite (`lamDen_total`). -/
theorem lamLast_iff {D : Obj} (G : _root_.Rel (Obj.El .long) (Obj.El .long)) (V : _root_.Rel (Obj.El .long) (Obj.El D))
    (j : Obj.El .long) (d : D.El) :
    ((𝟙 _ ⊓ G ≫ flip G) ≫ Lang.lamDen G ≫ flip (Core.Rel.graph fun p : Obj.El (.prod (.arr .long) .long) => p.1 ++ [p.2]) ≫
      Core.Rel.graph Prod.snd ≫ V) j d ↔ ∃ p, G j p ∧ (∀ q, G j q → ¬ Obj.lt .long p q) ∧ V p d := by
  constructor
  · rintro ⟨_, ⟨rfl, -⟩, ys, hl, ⟨zs, z⟩, hz, p, hp, hv⟩
    simp only [flip, Core.Rel.graph] at hz hp
    subst hz; subst hp
    obtain ⟨hs, hm⟩ := (Lang.lamDen_iff _ _ _).1 hl
    refine ⟨p, (hm p).1 (by simp), fun q hq hlt => ?_, hv⟩
    rcases List.mem_append.1 ((hm q).2 hq) with hq' | hq'
    · exact Obj.lt_asymm _ ((List.pairwise_append.1 hs).2.2 q hq' p (by simp)) hlt
    · simp only [List.mem_singleton] at hq'; subst hq'; exact Obj.lt_irrefl _ _ hlt
  · rintro ⟨p, hp, hmax, hv⟩
    obtain ⟨ys, hys⟩ := Lang.lamDen_total G j ((List.finRange (2 ^ 64)).map fun i => (UInt64.ofFin i).toInt64)
      (fun q _ => List.mem_map.2 ⟨q.toUInt64.toFin, List.mem_finRange _, by simp⟩) (fun q r _ _ e => Obj.key_inj _ q r e)
    obtain ⟨hs, hm⟩ := (Lang.lamDen_iff _ _ _).1 hys
    have hpm := (hm p).2 hp
    have hne : ys ≠ [] := fun h => by simp [h] at hpm
    have e := List.dropLast_append_getLast hne
    have hlast : ys.getLast hne = p := by
      by_contra hne'
      have hin : p ∈ ys.dropLast := by
        rw [← e] at hpm
        rcases List.mem_append.1 hpm with h | h
        · exact h
        · simp only [List.mem_singleton] at h; exact absurd h.symm hne'
      have hs' := hs; rw [← e] at hs'
      exact hmax _ ((hm _).1 (List.getLast_mem hne)) ((List.pairwise_append.1 hs').2.2 p hin _ (by simp))
    refine ⟨j, ⟨rfl, p, hp, hp⟩, ys, hys, (ys.dropLast, p), ?_, p, rfl, hv⟩
    simp only [flip, Core.Rel.graph]; rw [← hlast]; exact e.symm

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

end Tab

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
