module

public import Rel.Kernel.Scan
public import Rel.KernelSpec.Ids
public import Rel.KernelSpec.Search

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section


/-! The scan primitive's law (design §4, `raw_scan`; `raw_kscan` until 6.11 takes the name back from the driver's): an
answer `kscan` returns is the segmented prefix fold of `Op.eval` over the raw rows of its columns, cut to the answer
type's width. -/

namespace Rel.Kernel
open Column

theorem rawAll_ok {t : QAtomicType} {n : USize} {e : Enc} {a : Array UInt64} (h : rawAll t n e = .ok a) :
    a = e.raw t n ∧ a.size = n.toNat := by
  unfold rawAll at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem mapM_rawAll {s : QAtomicType} {n : USize} :
    ∀ {es : List Enc} {cs : List (Array UInt64)}, es.mapM (rawAll s n) = .ok cs →
      cs = es.map (·.raw s n) ∧ ∀ e ∈ es, (e.raw s n).size = n.toNat
  | [], cs, h => by cases h; simp
  | e :: es, cs, h => by
    rw [List.mapM_cons] at h
    cases ha : rawAll s n e with
    | error m => rw [ha] at h; cases h
    | ok a =>
      cases hb : es.mapM (rawAll s n) with
      | error m => rw [ha, hb] at h; cases h
      | ok bs =>
        rw [ha, hb] at h; cases h
        obtain ⟨rfl, hs⟩ := rawAll_ok ha
        obtain ⟨rfl, hr⟩ := mapM_rawAll hb
        exact ⟨rfl, by simpa [hs] using hr⟩

/-- `kscan`'s row fold: from no rows, it answers one word a row, row `i`'s being `op` folded over the other columns'
row `i` from the carry `kscanRow` picks. -/
theorem foldlM_kscanRow (op : Op) (g seed : Array UInt64) (xs : List (Array UInt64)) :
    ∀ (m : Nat) (out : Array UInt64), (List.range m).foldlM (kscanRow op g seed xs) #[] = .ok out →
      out.size = m ∧ ∀ i (hi : i < out.size), xs.foldlM (fun a x => op.eval a (x[i]?.getD 0))
        (if 0 < i ∧ g[i]?.getD 0 = 0 then out[i - 1]?.getD 0 else seed[i]?.getD 0) = .ok out[i] := by
  intro m
  induction m with
  | zero => intro out h; cases h; exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | succ m ih =>
    intro out h
    rw [List.range_succ, List.foldlM_append] at h
    cases hm : (List.range m).foldlM (kscanRow op g seed xs) #[] with
    | error e => rw [hm] at h; cases h
    | ok mid =>
      obtain ⟨hs, hrow⟩ := ih mid hm
      cases ha : xs.foldlM (fun a x => op.eval a (x[m]?.getD 0))
          (if 0 < m ∧ g[m]?.getD 0 = 0 then mid[m - 1]?.getD 0 else seed[m]?.getD 0) with
      | error e => simp [hm, kscanRow, ha, bind, Except.bind, Functor.map, Except.map] at h
      | ok a =>
        simp only [hm, kscanRow, ha, bind, Except.bind, List.foldlM_cons, List.foldlM_nil, Functor.map, Except.map,
          pure, Except.pure] at h
        cases h
        refine ⟨by simp [hs], fun i hi => ?_⟩
        simp only [Array.size_push] at hi
        -- the carry at row `i ≤ m` reads row `i - 1 < m`, which the push leaves as it was
        have hc : (if 0 < i ∧ g[i]?.getD 0 = 0 then (mid.push a)[i - 1]?.getD 0 else seed[i]?.getD 0) =
            (if 0 < i ∧ g[i]?.getD 0 = 0 then mid[i - 1]?.getD 0 else seed[i]?.getD 0) := by
          by_cases h0 : 0 < i
          · simp only [Array.getElem?_push, show i - 1 ≠ mid.size by omega, if_false]
          · simp [h0]
        rw [hc]
        by_cases him : i < m
        · rw [Array.getElem_push_lt (by omega)]; exact hrow i (by omega)
        · obtain rfl : i = m := by omega
          subst hs
          rw [Array.getElem_push_eq]; exact ha

/-- `l.mapM f` answers one word per word, each `f` of the word in its place. -/
theorem mapM_get {f : UInt64 → Except String UInt64} :
    ∀ {l l' : List UInt64}, l.mapM f = .ok l' → l'.length = l.length ∧ ∀ i < l.length, f (l[i]?.getD 0) = .ok (l'[i]?.getD 0)
  | [], l', h => by cases h; simp
  | x :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error m => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hl : l.mapM f with
      | error m => simp [hx, hl, bind, Except.bind] at h
      | ok ys =>
        simp only [hx, hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨hn, hr⟩ := mapM_get hl
        refine ⟨by simp [hn], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hx
        | succ i => simpa using hr i (by simpa using hi)

/-- **`chainAll c` is `chain c` word by word.** -/
theorem chainAll_ok {c : List (Op × UInt64)} {a b : Array UInt64} (h : chainAll c a = .ok b) :
    b.size = a.size ∧ ∀ i < a.size, chain c (a[i]?.getD 0) = .ok (b[i]?.getD 0) := by
  unfold chainAll at h
  cases hm : a.toList.mapM (chain c) with
  | error m => simp [hm, Functor.map, Except.map] at h
  | ok l =>
    simp only [hm, Functor.map, Except.map, Except.ok.injEq] at h; subst h
    obtain ⟨hn, hr⟩ := mapM_get hm
    exact ⟨by simpa using hn, fun i hi => by simpa using hr i (by simpa using hi)⟩

/-- **`kscan`'s columns through `chain pre`**: each column of `es` held `n` raw words, and its chained column holds `n`
words, `chain pre` of the raw word in each place. -/
theorem mapM_chain {s : QAtomicType} {n : USize} {pre : List (Op × UInt64)} :
    ∀ {es : List Enc} {cs : List (Array UInt64)}, es.mapM (fun e => rawAll s n e >>= chainAll pre) = .ok cs →
      cs.length = es.length ∧ ∀ p ∈ es.zip cs, (p.1.raw s n).size = n.toNat ∧ p.2.size = n.toNat ∧
        ∀ i < n.toNat, chain pre ((p.1.raw s n)[i]?.getD 0) = .ok (p.2[i]?.getD 0)
  | [], cs, h => by cases h; simp
  | e :: es, cs, h => by
    rw [List.mapM_cons] at h
    generalize hb : es.mapM (fun e => rawAll s n e >>= chainAll pre) = B at h
    cases ha : rawAll s n e with
    | error m => simp [ha, bind, Except.bind] at h
    | ok a =>
      obtain ⟨rfl, hs⟩ := rawAll_ok ha
      cases hc : chainAll pre (e.raw s n) with
      | error m => simp [ha, hc, bind, Except.bind] at h
      | ok c =>
        cases B with
        | error m => simp [ha, hc, bind, Except.bind] at h
        | ok bs =>
          simp only [ha, hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; subst h
          obtain ⟨hcs, hcr⟩ := chainAll_ok hc
          obtain ⟨hl, hP⟩ := mapM_chain hb
          refine ⟨by simp [hl], fun p hp => ?_⟩
          simp only [List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨hs, hcs.trans hs, fun i hi => hcr i (by omega)⟩
          · exact hP p hp

/-- The empty chain is the identity. -/
theorem chainAll_nil : chainAll [] = pure := by
  funext a
  have : ∀ l : List UInt64, l.mapM (chain []) = .ok l := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.mapM_cons, ih]; rfl
  simp [chainAll, this, Functor.map, Except.map, pure, Except.pure]


/-- A lock-step source list, every source holding `n` rows, is read as its columns alone. -/
theorem mapM_pairs {s : QAtomicType} {n : USize} {pre : List (Op × UInt64)} :
    ∀ {es : List (USize × Enc)}, (∀ p ∈ es, p.1 = n) →
      es.mapM (fun p => rawAll s p.1 p.2 >>= chainAll pre) = (es.map (·.2)).mapM (fun e => rawAll s n e >>= chainAll pre)
  | [], _ => rfl
  | p :: es, h => by
    rw [List.mapM_cons, List.map_cons, List.mapM_cons, h p (by simp), mapM_pairs fun q hq => h q (by simp [hq])]

/-- No null word needs filling where the op has no null order (`Op.nulFold`) or no source holds a null: the premise
`hF` of every lemma that unfolds `kscanCols`, a concrete op other than `min`/`max` discharging it by `Or.inl rfl`. -/
theorem nulFillOf_none {op : Op} {es : List (USize × Enc)} (h : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false) :
    nulFillOf op es = none := by
  unfold nulFillOf
  rcases h with h | h
  · simp [h]
  · have : (es.any fun p => hasNul p.2) = false := List.any_eq_false.mpr fun p hp => by simp [h p hp]
    cases hm : op.nulFold.map (·.2) <;> simp [Option.filter, this]

/-- **`kscanCols` of a call that is no stream**: every source held `n` rows, and the columns are the sources' own, but
that `null` reads the first source's flags (`foRNuls`) in place of its words; no flags are carried. -/
theorem kscanCols_lock {op : Op} {s : QAtomicType} {n : USize} {es : List (USize × Enc)} {pre post : List (Op × UInt64)}
    {ws : List (Array UInt64)} {ns : List (Array UInt64)} (hs : kscanStream op es pre post = false)
    (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false)
    (h : kscanCols op s n es pre post = .ok (ws, ns)) :
    (∀ p ∈ es, p.1 = n) ∧ ns = [] ∧ ∃ ws', (es.map (·.2)).mapM (fun e => rawAll s n e >>= chainAll pre) = .ok ws' ∧
      ws = (if op = .null then es.take 1 else []).map (fun p => foRNuls p.1 p.2) ++
        ws'.drop (if op = .null then es.take 1 else []).length := by
  unfold kscanCols at h
  simp only [hs, Bool.false_eq_true, if_false] at h
  cases hm : es.mapM (fun p => rawAll s p.1 p.2 >>= chainAll pre) with
  | error m => rw [hm] at h; simp [bind, Except.bind] at h
  | ok ws' =>
    rw [hm] at h; simp only [bind, Except.bind] at h
    by_cases hn : es.any (·.1 != n) = true
    · simp [hn] at h
    · have hl : ∀ p ∈ es, p.1 = n := fun p hp =>
        Classical.byContradiction fun hp' => hn (List.any_eq_true.mpr ⟨p, hp, by simpa using hp'⟩)
      simp only [hn, Bool.false_eq_true, if_false, nulFillOf_none hF] at h
      cases hf : (es.drop (if op = .null then es.take 1 else []).length).forM fun p => noNul "kscan" p.1 p.2 with
      | error m => simp [hf, pure, Except.pure] at h
      | ok u =>
        simp only [hf, pure, Except.pure] at h
        cases h
        exact ⟨hl, rfl, ws', by rw [← mapM_pairs hl]; exact hm, rfl⟩

/-- **What an answer's step owes its words** (`wordsFoR ws nul step`): 1, or a step the layout admits (`Column.stepOk`) at
a column with no null row that divides the difference of any two words of one `2 ^ lgEnc`-row block, so each reads back
(`Verify.foROpt_encode`'s `hstep`, `hdvd`). -/
def StepFits (ws : Array UInt64) (nul : ByteArray) (step : UInt64) : Prop :=
  step = 1 ∨ (1 ≤ step ∧ step < 0x8000000000000000) ∧ (∀ j < ws.size, Column.bitAt nul j = false) ∧
    ∀ i j (hi : i < ws.size) (hj : j < ws.size), i / 2 ^ Column.lgEnc = j / 2 ^ Column.lgEnc →
      (step.toNat : Int) ∣ ws[j].toInt64.toInt - ws[i].toInt64.toInt

/-- **`kscanStep` fits the answer**: it is 1, or the call is no stream and folds no null (`nulFillOf`), so `kscanCols`
carries no flags and the null bitmap `kscan` writes is empty, and its `dc` test makes it divide every word's difference
from its block's first, so any two of one block. -/
theorem kscanStep_fits {op : Op} {s t : QAtomicType} {n : USize} {seg : Option Enc} {es : List (USize × Enc)}
    {pre post : List (Op × UInt64)} {cs ns : List (Array UInt64)} (hc : kscanCols op s n es pre post = .ok (cs, ns))
    (ws : Array UInt64) (nul : ByteArray) :
    StepFits ws (if ns.any (·.any (· != 0)) then nul else .empty) (kscanStep op t seg es pre post cs ws) := by
  unfold kscanStep
  extract_lets chainF one src stepOf B dc
  generalize src = sr; generalize chainF pre = P; generalize chainF post = Q
  rcases sr with _ | ⟨i, f⟩ <;> rcases P with _ | p <;> rcases Q with _ | q <;> try exact .inl rfl
  dsimp only
  generalize p * f * q = c
  generalize c * stepOf ((es[i]?.map (·.2)).getD (.foR .empty .empty)) = S
  generalize hg : (seg.isNone && !kscanStream op es pre post && (nulFillOf op es).isNone && t != .u1 && decide (1 ≤ c) &&
    decide (2 ≤ S) && decide (S < 2 ^ 63) && dc S) = g
  cases g
  · exact .inl rfl
  · rw [if_pos rfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hg
    obtain ⟨⟨⟨⟨⟨⟨⟨-, hs⟩, hF⟩, -⟩, -⟩, h2⟩, h63⟩, hdc⟩ := hg
    have hF' : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false := by
      unfold nulFillOf at hF
      cases h : op.nulFold with
      | none => exact .inl rfl
      | some k => right; simpa [h, Option.filter] using hF
    obtain ⟨-, rfl, -⟩ := kscanCols_lock hs hF' hc
    have hSn : ((S.toNat.toUInt64).toNat : Int) = S := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    refine .inr ⟨⟨?_, ?_⟩, fun j _ => by simp [Verify.bitAt_empty], fun i j hi hj hij => ?_⟩
    · rw [UInt64.le_iff_toNat_le]; simp only [UInt64.toNat_one]; omega
    · rw [UInt64.lt_iff_toNat_lt]; simp only [UInt64.toNat_ofNat]; omega
    rw [hSn]
    simp only [dc, B, List.all_eq_true, List.mem_range, beq_iff_eq] at hdc
    have hdi := Int.dvd_of_emod_eq_zero (hdc i hi)
    have hdj := Int.dvd_of_emod_eq_zero (hdc j hj)
    rw [show j / 2 ^ Column.lgEnc * 2 ^ Column.lgEnc = i / 2 ^ Column.lgEnc * 2 ^ Column.lgEnc by rw [hij]] at hdj
    simp only [ws.getElem?_eq_getElem hi, ws.getElem?_eq_getElem hj, Option.getD_some] at hdi hdj
    have h := Int.dvd_sub hdj hdi
    rwa [show ∀ a b c : Int, a - c - (b - c) = a - b from fun a b c => by omega] at h

/-- **A stream or a null-filling map answers at step 1**: `kscanStep`'s guard refuses both. -/
theorem kscanStep_one {op t seg es pre post cs ws}
    (h : kscanStream op es pre post = true ∨ (nulFillOf op es).isSome = true) :
    kscanStep op t seg es pre post cs ws = 1 := by
  unfold kscanStep
  extract_lets chainF one src stepOf B dc
  generalize src = sr; generalize chainF pre = P; generalize chainF post = Q
  rcases sr with _ | ⟨i, f⟩ <;> rcases P with _ | p <;> rcases Q with _ | q <;> try rfl
  dsimp only
  rcases h with h | h
  · simp [h]
  · have h' : (nulFillOf op es).isNone = false := by cases hh : nulFillOf op es <;> simp_all
    simp [h']

/-- **The answer's encoding reads back**: the words `O` of `m` rows, each cut to a boolean's low bit at `u1`, encoded
whole at 8 bytes with no null (`kscan`'s last step), read at `t` of `w` bytes are `O` cut to `t`'s width. -/
theorem raw_encWords (t : QAtomicType) (w : Nat) (ht : t.width = some w) (m : USize) (O : Array UInt64)
    (hOs : O.size = m.toNat) (step : UInt64 := 1)
    (hS : StepFits (O.map fun v => if t = .u1 then v % 2 else v) .empty step := by exact .inl rfl) :
    (Coc.encode (USize.ofNat32 8 (by decide)) ((O.map fun v => if t = .u1 then v % 2 else v).foldl
      (init := .empty) fun acc w => Column.pushBits acc w 8) .empty step).raw t m =
      O.map fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w)) := by
  -- every `foR` is read cut to `t`'s width, a boolean's being one bit
  have hraw : ∀ M P : ByteArray, (Enc.foR M P : Enc).raw t m = (Array.range m.toNat).map fun i =>
      UInt64.ofNat ((Column.foRBits M P (Column.blockStarts M) i).toNat % 2 ^ (if t = .u1 then 1 else 8 * w)) := by
    intro M P
    by_cases hb : t = .u1
    · subst hb; simp [Enc.raw]
    · rw [Verify.raw_foR t w ht hb]; simp [hb]
  -- the words, encoded whole at 8 bytes, read back exactly (`foRBits_encode`), then cut to `t`'s width
  have h8 : USize.ofNat32 8 (by decide) = (8 : Nat).toUSize := USize.toNat_inj.mp (by
    rcases System.Platform.numBits_eq with h | h <;> simp [h])
  generalize hW : O.map (fun v => if t = .u1 then v % 2 else v) = W at hS
  have hWs : W.size = m.toNat := by subst hW; simp [hOs]
  generalize hX : W.foldl (init := ByteArray.empty) (fun acc w => Column.pushBits acc w 8) = X
  obtain ⟨hxs, -, hxg⟩ := Verify.foldl_pushBits (fun v => v) 8 (by decide) W.toList ByteArray.empty
  rw [Array.foldl_toList, hX] at hxs hxg
  simp only [show ByteArray.empty.size = 0 from rfl, Nat.zero_add, Array.length_toList] at hxs hxg
  simp only [Coc.encode]
  rw [hraw]
  have hkey : ∀ i (hi : i < W.size), (Coc.keyAt 8 X i).toUInt64 = W[i] := fun i hi => by
    have h1 : (Coc.keyAt 8 X i).toUInt64.toNat % 2 ^ (8 * 8) = (Column.bitsAt X (i * 8) 8).toNat :=
      Verify.sext_bits 8 (by decide) (by decide) _ (Verify.bitsAt_lt _ _ _ (by decide))
    rw [Nat.mod_eq_of_lt (UInt64.toNat_lt _), Nat.mul_comm, hxg i (by simpa using hi),
      Verify.ofNat_toNat_mod64, Array.getElem_toList] at h1
    exact UInt64.toNat_inj.mp h1
  apply Array.ext (by simp [hOs])
  intro i h1 h2
  have hi : i < W.size := by simpa [hWs] using h1
  have hu := hkey i hi
  simp only [Array.getElem_map, Array.getElem_range, h8]
  rw [Verify.foRBits_encode Column.lgEnc (by decide) step 8 (by decide) (by decide) X i (by rw [hxs]; omega)
    (fun j hj hji => by
      rcases hS with rfl | ⟨-, -, hd⟩
      · exact Int.one_dvd _
      · have hj' : j < W.size := by rw [hxs] at hj; omega
        simpa [← hkey i hi, ← hkey j hj'] using hd i j hi hj' hji.symm), hu]
  subst hW
  by_cases hb : t = .u1 <;> simp [hb]

/-- **`raw_scan`** (design §4), at any segment marks and chains: an answer of `kscan` read back at its type `t` of `w`
bytes is the word sequence `out` of one word a row, each cut to `t`'s width (a boolean's to its low bit). `out` is
`chain post` of `out₀`, whose row `i` is `op` folded over the columns after the first at row `i` (each word through
`chain pre`: the columns `cs'`), from `out₀`'s previous row, or from the first column's row `i` (`c'`) where the marks
`g` (`segAll`) start a segment there (row 0 always); every column held `n` raw words. With `rev` every column, `g`
included, is reversed before the fold and `out` after it. The fold result `r.2` is `out`'s last word (the row visited
last) cut the same way, `none` where `out` is empty. The columns `c' :: cs'` are the sources' words `ws'`, but that for
`null` the first is the first source's flags `foRNuls n e₀` (a null row is the all-ones residual). -/
theorem raw_kscanChain (op : Op) (rev : Bool) (s t : QAtomicType) (w : Nat) (ht : t.width = some w) (n : USize)
    (seg : Option Enc) (es : List (USize × Enc)) (pre post : List (Op × UInt64)) (r : Enc × Option UInt64)
    (hs : kscanStream op es pre post = false) (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false)
    (h : kscan op rev s t n seg es pre post = .ok r) :
    ∃ g, segAll n seg = .ok g ∧ (∀ p ∈ es, p.1 = n) ∧
    ∃ c' cs', (∃ e₀ es₀ ws', es.map (·.2) = e₀ :: es₀ ∧
        (es.map (·.2)).mapM (fun e => rawAll s n e >>= chainAll pre) = .ok ws' ∧
        c' :: cs' = if op = .null then foRNuls n e₀ :: ws'.drop 1 else ws') ∧
    ∃ out₀ out : Array UInt64, out₀.size = n.toNat ∧ chainAll post out₀ = .ok out ∧
      r.1.raw t n = (if rev then out.reverse else out).map
        (fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) ∧
      r.2 = out.back?.map (fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) ∧
      ∀ i (hi : i < out₀.size),
        (cs'.map fun a => if rev then a.reverse else a).foldlM (fun a x => op.eval a (x[i]?.getD 0))
          (if 0 < i ∧ (if rev then g.reverse else g)[i]?.getD 0 = 0
           then out₀[i - 1]?.getD 0 else (if rev then c'.reverse else c')[i]?.getD 0) = .ok out₀[i] := by
  obtain ⟨e, v⟩ := r
  dsimp only
  unfold kscan at h
  by_cases hd : kscanRefuses op n es pre post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i g hg
  split at h; · cases h
  rename_i cs hc
  split at h; · cases h
  rename_i c cs' ns
  obtain ⟨hl, hns, ws', hm, hcs⟩ := kscanCols_lock hs hF hc
  split at h; · cases h
  rename_i out₀ hf
  split at h; · cases h
  rename_i out hp
  split at h; · cases h
  rename_i w' hw
  rw [ht] at hw; cases hw
  split at h; · cases h
  rename_i nl hnl
  obtain ⟨hos, hrow⟩ := foldlM_kscanRow _ _ _ _ _ _ hf
  have hps := (chainAll_ok hp).1
  subst hns
  cases h
  refine ⟨g, hg, hl, c, cs', ?_, out₀, out, hos, hp, ?_, rfl, hrow⟩
  · cases es with
    | nil =>
      simp only [List.map_nil, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
      subst hm; simp at hcs
    | cons p ps =>
      refine ⟨p.2, ps.map (·.2), ws', by simp, hm, ?_⟩
      have hp1 := hl p (by simp)
      by_cases hn0 : op = .null <;> simp [hn0, hp1] at hcs ⊢ <;> exact hcs
  replace hos : out.size = n.toNat := hps.trans hos
  simp only [show (([] : List (Array UInt64)).any fun x => x.any fun x : UInt64 => x != 0) = false by simp,
    Bool.false_eq_true, if_false]
  have hfit := fun ws => kscanStep_fits (t := t) (seg := seg) hc ws .empty
  simp only [ite_self] at hfit
  exact raw_encWords t w ht n _ (by split <;> simp [hos]) _ (hfit _)

/-- **`raw_scan` at a column of segment marks and no chain** (`raw_kscanChain`): every column, `seg` included, held `n`
raw words, and they are the columns the fold reads. -/
theorem raw_kscan (op : Op) (hnl : op ≠ .null) (rev : Bool) (s t : QAtomicType) (w : Nat) (ht : t.width = some w) (n : USize)
    (seg : Enc) (es : List (USize × Enc)) (r : Enc × Option UInt64) (hs : kscanStream op es [] [] = false)
    (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false)
    (h : kscan op rev s t n seg es = .ok r) :
    (seg.raw .u1 n).size = n.toNat ∧ (∀ p ∈ es, p.1 = n ∧ (p.2.raw s n).size = n.toNat) ∧
    ∃ c cs, es.map (·.2) = c :: cs ∧ ∃ out : Array UInt64, out.size = n.toNat ∧
      r.1.raw t n = (if rev then out.reverse else out).map
        (fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) ∧
      r.2 = out.back?.map (fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) ∧
      ∀ i (hi : i < out.size),
        ((cs.map (·.raw s n)).map fun a => if rev then a.reverse else a).foldlM (fun a x => op.eval a (x[i]?.getD 0))
          (if 0 < i ∧ (if rev then (seg.raw .u1 n).reverse else seg.raw .u1 n)[i]?.getD 0 = 0
           then out[i - 1]?.getD 0 else (if rev then (c.raw s n).reverse else c.raw s n)[i]?.getD 0) = .ok out[i] := by
  obtain ⟨g, hg, hl, c', cs', ⟨e₀, es₀, ws', -, hc, hcs⟩, out₀, out, hos, hp, he, hv, hrow⟩ :=
    raw_kscanChain op rev s t w ht n seg es [] [] r hs hF h
  rw [if_neg hnl] at hcs
  rw [← hcs] at hc
  simp only [segAll] at hg
  obtain ⟨rfl, hgs⟩ := rawAll_ok hg
  rw [chainAll_nil] at hp hc; cases hp
  simp only [bind_pure] at hc
  obtain ⟨hl', hsz⟩ := mapM_rawAll hc
  cases es with
  | nil => cases hl'
  | cons p ps =>
    simp only [List.map_cons, List.cons.injEq] at hl'; obtain ⟨rfl, rfl⟩ := hl'
    exact ⟨hgs, fun q hq => ⟨hl q hq, hsz q.2 (List.mem_map_of_mem hq)⟩, p.2, ps.map (·.2), rfl, _, hos, he, hv, hrow⟩

/-- Row `i` of a source's null flag, as `foRNuls` holds it. -/
def rdNul (n : USize) (e : Enc) (i : Nat) : UInt64 := (foRNuls n e)[i]?.getD 0

/-- Row `i` of a source's word where a null reads as `fill` (`nulFillOf`): what `kscan` folds of a `min`/`max` call. -/
def rdFill (fill : UInt64) (s : QAtomicType) (n : USize) (e : Enc) (i : Nat) : UInt64 :=
  if rdNul n e i != 0 then fill else (e.raw s n)[i]?.getD 0

theorem fillNul_get {k : UInt64} {fl w : Array UInt64} {i : Nat} (hi : i < w.size) :
    (fillNul k fl w)[i]?.getD 0 = if fl[i]?.getD 0 != 0 then k else w[i]?.getD 0 := by
  simp [fillNul, hi]

/-- **`kscanCols` of a call with a null source and an op that orders null** (`Op.nulFold = some (b, fill)`): every
source held `n` rows, the columns are the sources' words with `fill` at each null row, and the flag columns are the
sources' own (`foRNuls`). -/
theorem kscanCols_fill {op b : Op} {fill : UInt64} {s : QAtomicType} {n : USize} {es : List (USize × Enc)}
    {ws ns : List (Array UInt64)} {post : List (Op × UInt64)} (hs : kscanStream op es [] post = false)
    (hnf : op.nulFold = some (b, fill)) (hn : ∃ p ∈ es, hasNul p.2 = true) (h : kscanCols op s n es [] post = .ok (ws, ns)) :
    (∀ p ∈ es, p.1 = n) ∧ (∀ p ∈ es, (p.2.raw s n).size = n.toNat) ∧
      ws = es.map (fun p => fillNul fill (foRNuls n p.2) (p.2.raw s n)) ∧ ns = es.map fun p => foRNuls n p.2 := by
  unfold kscanCols at h
  simp only [hs, Bool.false_eq_true, if_false] at h
  cases hm : es.mapM (fun p => rawAll s p.1 p.2 >>= chainAll []) with
  | error m => rw [hm] at h; simp [bind, Except.bind] at h
  | ok ws' =>
    rw [hm] at h; simp only [bind, Except.bind] at h
    by_cases hn' : es.any (·.1 != n) = true
    · simp [hn'] at h
    · have hl : ∀ p ∈ es, p.1 = n := fun p hp =>
        Classical.byContradiction fun hp' => hn' (List.any_eq_true.mpr ⟨p, hp, by simpa using hp'⟩)
      have hf : nulFillOf op es = some fill := by
        obtain ⟨p, hp, hp'⟩ := hn
        simp [nulFillOf, hnf, Option.filter]
        exact ⟨p.1, p.2, hp, hp'⟩
      simp only [hn', Bool.false_eq_true, if_false, hf, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [mapM_pairs hl, chainAll_nil] at hm
      simp only [bind_pure] at hm
      obtain ⟨hr, hsz⟩ := mapM_rawAll hm
      subst hr
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hl, fun p hp => hsz p.2 (List.mem_map_of_mem hp), ?_, ?_⟩
      · have : ∀ l : List (USize × Enc), (∀ p ∈ l, p.1 = n) →
            (l.zip ((l.map (·.2)).map (·.raw s n))).map (fun q => fillNul fill (foRNuls q.1.1 q.1.2) q.2) =
              l.map (fun p => fillNul fill (foRNuls n p.2) (p.2.raw s n)) := by
          intro l; induction l with
          | nil => simp
          | cons p l ih =>
            intro hl'
            simp only [List.map_cons, List.zip_cons_cons, hl' p (List.mem_cons_self ..)]
            rw [ih fun q hq => hl' q (List.mem_cons_of_mem _ hq)]
        exact this es hl
      · exact List.map_congr_left fun p hp => by rw [hl p hp]

/-- **The fold result is the answer's last-visited row**: `kscan`'s second component is word `n − 1` of its answer read
at `t` (word 0 under `rev`), and `none` exactly at `n = 0`. -/
theorem kscan_last {op : Op} {rev : Bool} {s t : QAtomicType} {w : Nat} (ht : t.width = some w) {n : USize}
    {seg : Option Enc} {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {r : Enc × Option UInt64}
    (hs : kscanStream op es pre post = false) (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false)
    (h : kscan op rev s t n seg es pre post = .ok r) :
    r.2 = (r.1.raw t n)[if rev then 0 else n.toNat - 1]? := by
  obtain ⟨-, -, -, -, -, -, out₀, out, hos₀, hp, he, hv, -⟩ := raw_kscanChain op rev s t w ht n seg es pre post r hs hF h
  have hos : out.size = n.toNat := (chainAll_ok hp).1.trans hos₀
  rw [he, hv, Array.back?_eq_getElem?]
  rcases Nat.eq_zero_or_pos out.size with h0 | h0
  · cases rev <;> simp [h0]
  · cases rev <;> simp [hos, show 0 < n.toNat by omega] <;> exact ⟨_, Array.getElem?_eq_getElem (by omega), rfl⟩

theorem endRows_map (g a : Array UInt64) (f : UInt64 → UInt64) : endRows g (a.map f) = (endRows g a).map f := by
  unfold endRows
  rw [Array.size_map]
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_map, List.getElem_toArray]
  have hm := List.mem_filter.1 (List.getElem_mem (by simpa using h2) : _ ∈ _)
  simp only [List.mem_range] at hm
  simp [Array.getElem?_eq_getElem hm.1]

theorem endRows_size_le (g a : Array UInt64) : (endRows g a).size ≤ a.size := by
  unfold endRows
  simpa using (List.length_filter_le _ (List.range a.size))

/-- **`ends` keeps the last row of each segment**: the answer of `kscan` with `ends` is the answer without it reduced to
the rows `endRows` keeps (in fold order: reversed under `rev`) over the segment marks `g`, and the fold result is the
same. -/
theorem kscan_ends {op : Op} {rev : Bool} {s t : QAtomicType} {w : Nat} (ht : t.width = some w) {n : USize}
    {seg : Option Enc} {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {r r' : Enc × Option UInt64}
    (hs : kscanStream op es pre post = false) (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false)
    (h : kscan op rev s t n seg es pre post = .ok r) (he : kscan op rev s t n seg es pre post true = .ok r') :
    r'.2 = r.2 ∧ ∃ g, segAll n seg = .ok g ∧ ∃ m : USize,
      m.toNat = (endRows (if rev then g.reverse else g) (if rev then (r.1.raw t n).reverse else r.1.raw t n)).size ∧
      r'.1.raw t m = if rev then (endRows (if rev then g.reverse else g)
        (if rev then (r.1.raw t n).reverse else r.1.raw t n)).reverse else
        endRows (if rev then g.reverse else g) (if rev then (r.1.raw t n).reverse else r.1.raw t n) := by
  obtain ⟨e, v⟩ := r
  obtain ⟨e', v'⟩ := r'
  dsimp only
  unfold kscan at h he
  by_cases hd : kscanRefuses op n es pre post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h he
  split at h; · cases h
  rename_i g hg
  simp only [hg] at he
  split at h; · cases h
  rename_i cs hc
  simp only [hc] at he
  split at h; · cases h
  rename_i c cs' ns
  obtain ⟨hl, hns, ws', hm, hcs⟩ := kscanCols_lock hs hF hc
  simp only at he
  split at h; · cases h
  rename_i out₀ hf
  simp only [hf] at he
  split at h; · cases h
  rename_i out hp
  simp only [hp] at he
  split at h; · cases h
  rename_i w' hw
  rw [ht] at hw; cases hw
  simp only [ht] at he
  split at h; · cases h
  rename_i nl hnl
  simp only [hnl] at he
  obtain ⟨hos, -⟩ := foldlM_kscanRow _ _ _ _ _ _ hf
  have hps := (chainAll_ok hp).1
  subst hns
  simp only [if_true] at he
  cases h; cases he
  simp only [show (([] : List (Array UInt64)).any fun x => x.any fun x : UInt64 => x != 0) = false by simp,
    Bool.false_eq_true, if_false]
  have hsz : (if rev then out.reverse else out).size = n.toNat := by split <;> simp [hps, hos]
  have hfit := fun ws => kscanStep_fits (t := t) (seg := seg) hc ws .empty
  simp only [ite_self] at hfit
  rw [raw_encWords t w ht n _ hsz _ (hfit _)]
  refine ⟨trivial, g, hg, ?_⟩
  have key : (if rev then ((if rev then out.reverse else out).map fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))).reverse
      else (if rev then out.reverse else out).map fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) =
      out.map fun v => UInt64.ofNat (v.toNat % 2 ^ (if t = .u1 then 1 else 8 * w)) := by
    cases rev <;> simp [Array.map_reverse]
  rw [key, endRows_map]
  obtain ⟨m, hm⟩ : ∃ m : USize, m.toNat = (endRows (if rev then g.reverse else g) out).size :=
    ⟨USize.ofNat _, USize.toNat_ofNat_of_lt (by
      have := endRows_size_le (if rev then g.reverse else g) out
      have := n.toNat_lt_size; omega)⟩
  refine ⟨m, by simpa using hm, ?_⟩
  have hO : (if rev then (endRows (if rev then g.reverse else g) out).reverse
      else endRows (if rev then g.reverse else g) out).size = m.toNat := by cases rev <;> simpa using hm.symm
  rw [raw_encWords t w ht m _ hO _ (hfit _)]
  cases rev <;> simp [Array.map_reverse]

/-- **`ends` refuses nothing the plain call answers**: `ends` only cuts the answer's rows (`endRows`), after every step
that can fail, so the call without it answers too and `kscan_ends` relates the two. -/
theorem kscan_ends_ok {op : Op} {rev : Bool} {s t : QAtomicType} {n : USize} {seg : Option Enc}
    {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {r' : Enc × Option UInt64}
    (h : kscan op rev s t n seg es pre post true = .ok r') : ∃ r, kscan op rev s t n seg es pre post = .ok r := by
  unfold kscan at h ⊢
  by_cases hd : kscanRefuses op n es pre post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind] at h
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h ⊢
  -- each `split at h` also fixes the same match in the goal
  repeat (split at h; · cases h)
  exact ⟨_, rfl⟩

/-! ## The shape of a chain on a block's interval (`Op.span`, `doc/kscan-derive.zh.typ` §3)

Why a Rust fast path of `kscan` may write a block's metadata without reading its rows: the bytes are those of the
body's `Coc.blockOf`, from the input block's metadata alone (`blockOf_chain`). The body names none of this. -/

/-- What `s'` says of the step `f` on the words of `s`: every one answers, inside `[s'.lo, s'.hi]`; at `s'.exact`,
`s` is exact, `f` is monotone there (either way) and sends the two ends to the two ends; at `s'.aff`, `f` is
`C·x + D` there and `s'.aff` is that after `s.aff`. -/
structure Span.Sound (f : UInt64 → Except String UInt64) (s s' : Span) : Prop where
  mem : ∀ x : UInt64, s.lo ≤ x.toInt64 → x.toInt64 ≤ s.hi → ∃ y, f x = .ok y ∧ s'.lo ≤ y.toInt64 ∧ y.toInt64 ≤ s'.hi
  mono : s'.exact → s.exact ∧
    ((∀ x x' y y' : UInt64, s.lo ≤ x.toInt64 → x.toInt64 ≤ x'.toInt64 → x'.toInt64 ≤ s.hi → f x = .ok y →
        f x' = .ok y' → y.toInt64 ≤ y'.toInt64) ∨
      (∀ x x' y y' : UInt64, s.lo ≤ x.toInt64 → x.toInt64 ≤ x'.toInt64 → x'.toInt64 ≤ s.hi → f x = .ok y →
        f x' = .ok y' → y'.toInt64 ≤ y.toInt64))
  ends : s'.exact → ∃ y z, f s.lo.toUInt64 = .ok y ∧ f s.hi.toUInt64 = .ok z ∧
    (y.toInt64 = s'.lo ∧ z.toInt64 = s'.hi ∨ y.toInt64 = s'.hi ∧ z.toInt64 = s'.lo)
  aff : ∀ c d, s'.aff = some (c, d) → ∃ c₀ d₀ C D, s.aff = some (c₀, d₀) ∧ c = C * c₀ ∧ d = C * d₀ + D ∧
    ∀ x : UInt64, s.lo ≤ x.toInt64 → x.toInt64 ≤ s.hi → ∃ y, f x = .ok y ∧ y.toInt64 = C * x.toInt64 + D

/-- A step computing the integer function `F`, monotone on `s`, has the span `spanEnds` of `F`'s ends. -/
theorem spanEnds_sound {f : UInt64 → Except String UInt64} {s s' : Span} {F : Int → Int} {e : Option (Int64 × Int64)}
    (hle : s.lo ≤ s.hi) (h : Op.spanEnds s (F s.lo.toInt) (F s.hi.toInt) e = some s')
    (hf : ∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt →
      ∃ y, f x = .ok y ∧ y.toInt64 = Int64.ofInt (F x.toInt64.toInt))
    (hm : (∀ u v, s.lo.toInt ≤ u → u ≤ v → v ≤ s.hi.toInt → F u ≤ F v) ∨
      (∀ u v, s.lo.toInt ≤ u → u ≤ v → v ≤ s.hi.toInt → F v ≤ F u))
    (ha : ∀ C D, e = some (C, D) → ∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt →
      Int64.ofInt (F x.toInt64.toInt) = C * x.toInt64 + D) :
    Span.Sound f s s' := by
  have hLH := Int64.le_iff_toInt_le.1 hle
  unfold Op.spanEnds at h
  split at h
  case isFalse => cases h
  rename_i hr
  cases h
  have hb : ∀ v, s.lo.toInt ≤ v → v ≤ s.hi.toInt → min (F s.lo.toInt) (F s.hi.toInt) ≤ F v ∧
      F v ≤ max (F s.lo.toInt) (F s.hi.toInt) := by
    intro v h1 h2
    rcases hm with hm | hm
    · have := hm _ _ (Int.le_refl _) h1 h2
      have := hm _ _ h1 h2 (Int.le_refl _)
      omega
    · have := hm _ _ (Int.le_refl _) h1 h2
      have := hm _ _ h1 h2 (Int.le_refl _)
      omega
  have hmin : Int64.minValue.toInt = -2 ^ 63 := Int64.toInt_minValue
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
  have ho : ∀ v : Int, min (F s.lo.toInt) (F s.hi.toInt) ≤ v → v ≤ max (F s.lo.toInt) (F s.hi.toInt) →
      (Int64.ofInt v).toInt = v := fun v h1 h2 => Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hlo := ho (min (F s.lo.toInt) (F s.hi.toInt)) (Int.le_refl _) (by omega)
  have hhi := ho (max (F s.lo.toInt) (F s.hi.toInt)) (by omega) (Int.le_refl _)
  -- the answer at a word of `s`, read as an integer
  have hv : ∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt →
      ∀ y, f x = .ok y → y.toInt64.toInt = F x.toInt64.toInt := by
    intro x h1 h2 y hy
    obtain ⟨z, hz, hz'⟩ := hf x h1 h2
    rw [hy] at hz; cases hz
    rw [hz']; exact ho _ (hb _ h1 h2).1 (hb _ h1 h2).2
  refine ⟨fun x h1 h2 => ?_, fun he => ⟨he, ?_⟩, fun _ => ?_, fun c d hcd => ?_⟩
  · rw [Int64.le_iff_toInt_le] at h1 h2
    obtain ⟨y, hy, -⟩ := hf x h1 h2
    refine ⟨y, hy, ?_⟩
    simp only [Int64.le_iff_toInt_le, hlo, hhi, hv x h1 h2 y hy]
    exact hb _ h1 h2
  · refine hm.imp (fun hm x x' y y' h1 h2 h3 hy hy' => ?_) (fun hm x x' y y' h1 h2 h3 hy hy' => ?_) <;>
    · rw [Int64.le_iff_toInt_le] at h1 h2 h3 ⊢
      rw [hv x h1 (by omega) y hy, hv x' (by omega) h3 y' hy']
      exact hm _ _ h1 h2 h3
  · have hl : s.lo.toUInt64.toInt64 = s.lo := Int64.toInt64_toUInt64 _
    have hh : s.hi.toUInt64.toInt64 = s.hi := Int64.toInt64_toUInt64 _
    obtain ⟨y, hy, -⟩ := hf s.lo.toUInt64 (by rw [hl]; omega) (by rw [hl]; omega)
    obtain ⟨z, hz, -⟩ := hf s.hi.toUInt64 (by rw [hh]; omega) (by rw [hh]; omega)
    have h1 := hv _ (by rw [hl]; omega) (by rw [hl]; omega) y hy
    have h2 := hv _ (by rw [hh]; omega) (by rw [hh]; omega) z hz
    rw [hl] at h1; rw [hh] at h2
    refine ⟨y, z, hy, hz, ?_⟩
    simp only [← Int64.toInt_inj, hlo, hhi, h1, h2]
    omega
  · obtain ⟨⟨C, D⟩, rfl, hq⟩ := Option.bind_eq_some_iff.1 hcd
    obtain ⟨⟨c₀, d₀⟩, hs, heq⟩ := Option.map_eq_some_iff.1 hq
    cases heq
    refine ⟨c₀, d₀, C, D, hs, rfl, rfl, fun x h1 h2 => ?_⟩
    rw [Int64.le_iff_toInt_le] at h1 h2
    obtain ⟨y, hy, hy'⟩ := hf x h1 h2
    exact ⟨y, hy, hy'.trans (ha C D rfl x h1 h2)⟩

/-- `v div c` rises with `v` for `c > 0` and falls for `c < 0`. -/
theorem fdiv_mono_left {c u v : Int} (h : u ≤ v) :
    (0 < c → u.fdiv c ≤ v.fdiv c) ∧ (c < 0 → v.fdiv c ≤ u.fdiv c) := by
  have pos : ∀ d u v : Int, 0 < d → u ≤ v → u.fdiv d ≤ v.fdiv d := fun d u v hd h => by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    exact Int.ediv_le_ediv hd h
  refine ⟨fun hc => pos c u v hc h, fun hc => ?_⟩
  have := pos (-c) (-v) (-u) (by omega) (by omega)
  simpa only [Int.neg_fdiv_neg] using this

/-- For `v > 0`, `c div v` falls with `v` when `c ≥ 0` and rises when `c < 0`. -/
theorem fdiv_anti_right (c : Int) {u v : Int} (hu : 0 < u) (h : u ≤ v) :
    (0 ≤ c → c.fdiv v ≤ c.fdiv u) ∧ (c < 0 → c.fdiv u ≤ c.fdiv v) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hq := Int.ediv_nonneg hc (show 0 ≤ v by omega)
    exact (Int.le_ediv_iff_mul_le hu).2
      (Int.le_trans (Int.mul_le_mul_of_nonneg_left h hq) (Int.ediv_mul_le c (by omega)))
  · have hq := Int.ediv_neg_of_neg_of_pos hc hu
    exact (Int.le_ediv_iff_mul_le (by omega)).2
      (Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) h) (Int.ediv_mul_le c (by omega)))

/-- A word inside an integer atom's range is the word of the value read from its low bits: `cast` leaves it. -/
theorem castWord_id {u t : QAtomicType} {a a' : Bool} {m m' : Nat} (hu : u.storeFmt? = some (.int a m))
    (ht : t.storeFmt? = some (.int a' m')) {x : UInt64}
    (h : max (QAtomicType.NumFmt.int a m).lo (QAtomicType.NumFmt.int a' m').lo ≤ x.toInt64.toInt ∧
      x.toInt64.toInt ≤ min (QAtomicType.NumFmt.int a m).hi (QAtomicType.NumFmt.int a' m').hi) :
    QAtomicType.castWord u t x = x := by
  have hx : x.toInt64.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
    show x.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [UInt64.toNat_toBitVec]
    split <;> split <;> omega
  have hlt := x.toNat_lt
  have key : ∀ (r : QAtomicType) (b : Bool) (k : Nat), r.storeFmt? = some (.int b k) →
      (QAtomicType.NumFmt.int b k).lo ≤ x.toInt64.toInt → x.toInt64.toInt ≤ (QAtomicType.NumFmt.int b k).hi →
      r.num (QAtomicType.ofBits r x) = x.toInt64.toInt ∧
        r.ofNum x.toInt64.toInt = QAtomicType.ofBits r x := by
    intro r b k hr h1 h2
    cases r <;> simp (config := {decide := true}) only [QAtomicType.storeFmt?, QAtomicType.ordNum,
      QAtomicType.numFmt?, QAtomicType.width, ite_true, ite_false, Option.bind_some, Option.bind_none,
      Option.some.injEq, reduceCtorEq, QAtomicType.NumFmt.int.injEq] at hr <;>
      obtain ⟨rfl, rfl⟩ := hr <;>
      simp [QAtomicType.NumFmt.lo, QAtomicType.NumFmt.hi] at h1 h2 <;>
      simp only [QAtomicType.ofBits, QAtomicType.num, QAtomicType.ofNum]
    case u8 | char =>
      have hn : x.toUInt8.toNat = x.toInt64.toInt := by simp; rw [hx] at h1 h2 ⊢; split at h2 <;> omega
      exact ⟨hn, by rw [← hn, Int.toNat_natCast, UInt8.ofNat_toNat]⟩
    case i64 | datetime => exact ⟨trivial, Int64.ofInt_toInt _⟩
    case i8 =>
      have hn : x.toUInt8.toInt8.toInt = x.toInt64.toInt := by
        show x.toUInt8.toBitVec.toInt = _
        rw [BitVec.toInt_eq_toNat_cond, hx]; rw [hx] at h1 h2; simp; split at h1 <;> split <;> omega
      exact ⟨hn, by rw [← hn, Int8.ofInt_toInt]⟩
    case i16 =>
      have hn : x.toUInt16.toInt16.toInt = x.toInt64.toInt := by
        show x.toUInt16.toBitVec.toInt = _
        rw [BitVec.toInt_eq_toNat_cond, hx]; rw [hx] at h1 h2; simp; split at h1 <;> split <;> omega
      exact ⟨hn, by rw [← hn, Int16.ofInt_toInt]⟩
    case i32 | date =>
      have hn : x.toUInt32.toInt32.toInt = x.toInt64.toInt := by
        show x.toUInt32.toBitVec.toInt = _
        rw [BitVec.toInt_eq_toNat_cond, hx]; rw [hx] at h1 h2; simp; split at h1 <;> split <;> omega
      exact ⟨hn, by rw [← hn, Int32.ofInt_toInt]⟩
  have h1 := key u a m hu (by omega) (by omega)
  have h2 := key t a' m' ht (by omega) (by omega)
  have hw : QAtomicType.word t (QAtomicType.ofBits t x) = x := by
    rw [QAtomicType.word, h2.1]
    exact UInt64.toNat_inj.1 (by simp only [UInt64.ofInt, UInt64.toNat_ofNat']; rw [hx]; split <;> omega)
  have hv : QAtomicType.value u (QAtomicType.ofBits u x) = some (x.toInt64.toInt, 0) := by
    simp only [QAtomicType.value, hu, h1.1]
    exact if_pos (by omega)
  have ho : QAtomicType.ofValue t (x.toInt64.toInt, 0) = some (QAtomicType.ofBits t x) := by
    simp only [QAtomicType.ofValue, ht, QAtomicType.intOf, Int.le_refl, if_true, Int.toNat_zero, Int.pow_zero,
      Int.mul_one, Option.bind_some]
    rw [if_pos (by omega), h2.2]
  simp [QAtomicType.castWord, QAtomicType.embed, hv, ho, hw]

/-- **`Op.span` is right**: the step on the words of `[s.lo, s.hi]`, the variable as `eval`'s second argument (a chain
step, `acc = false`) or its first (`acc = true`). -/
theorem Op.span_sound {o : Op} {acc : Bool} {k : UInt64} {s s' : Span} (hle : s.lo ≤ s.hi)
    (h : o.span acc k s = some s') :
    Span.Sound (fun x => if acc then o.eval x k else o.eval k x) s s' := by
  have hLH := Int64.le_iff_toInt_le.1 hle
  have hk : Int64.ofInt (Op.i k).toInt = k.toInt64 := Int64.ofInt_toInt _
  have hx : ∀ x : UInt64, Int64.ofInt x.toInt64.toInt = x.toInt64 := fun x => Int64.ofInt_toInt _
  have hc : (Op.i k).toInt = k.toInt64.toInt := rfl
  generalize hf : (fun x => if acc then o.eval x k else o.eval k x) = f
  have hf : ∀ x, f x = if acc then o.eval x k else o.eval k x := fun x => by rw [← hf]
  -- one lemma per shape `Op.span` uses
  have const : (∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt → f x = .ok k) →
      Op.spanEnds s (Op.i k).toInt (Op.i k).toInt (some (0, Op.i k)) = some s' → Span.Sound f s s' := by
    intro he h
    refine spanEnds_sound (F := fun _ => (Op.i k).toInt) hle h (fun x h1 h2 => ⟨_, he x h1 h2, hk.symm⟩)
      (.inl fun _ _ _ _ _ => Int.le_refl _) fun C D e x _ _ => ?_
    cases e; simp [Op.i]
  have ident : (∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt → f x = .ok x) →
      some s = some s' → Span.Sound f s s' := by
    intro he h
    cases h
    have he : ∀ x : UInt64, s.lo ≤ x.toInt64 → x.toInt64 ≤ s.hi → f x = .ok x := fun x h1 h2 =>
      he x (Int64.le_iff_toInt_le.1 h1) (Int64.le_iff_toInt_le.1 h2)
    have hl : s.lo.toUInt64.toInt64 = s.lo := Int64.toInt64_toUInt64 _
    have hh : s.hi.toUInt64.toInt64 = s.hi := Int64.toInt64_toUInt64 _
    have le : ∀ a : Int64, a ≤ a := fun a => Int64.le_iff_toInt_le.2 (Int.le_refl _)
    refine ⟨fun x h1 h2 => ⟨x, he x h1 h2, h1, h2⟩, fun e => ⟨e, .inl fun x x' y y' h1 h2 h3 hy hy' => ?_⟩,
      fun _ => ⟨_, _, he s.lo.toUInt64 (by rw [hl]; exact le _) (by rw [hl]; exact hle),
        he s.hi.toUInt64 (by rw [hh]; exact hle) (by rw [hh]; exact le _), .inl ⟨hl, hh⟩⟩,
      fun c d hcd => ⟨c, d, 1, 0, hcd, by simp, by simp, fun x h1 h2 => ⟨x, he x h1 h2, by simp⟩⟩⟩
    rw [Int64.le_iff_toInt_le] at h1 h2 h3
    rw [he x (Int64.le_iff_toInt_le.2 h1) (Int64.le_iff_toInt_le.2 (by omega))] at hy
    rw [he x' (Int64.le_iff_toInt_le.2 (by omega)) (Int64.le_iff_toInt_le.2 h3)] at hy'
    cases hy; cases hy'
    exact Int64.le_iff_toInt_le.2 h2
  -- a step answering the word whose value is `x`'s
  have same_word : ∀ x : UInt64, (∃ y, f x = .ok y ∧ y.toInt64 = Int64.ofInt x.toInt64.toInt) → f x = .ok x := by
    intro x ⟨y, hy, e⟩
    rw [hx] at e
    rw [hy, ← UInt64.toUInt64_toInt64 y, e, UInt64.toUInt64_toInt64]
  have shift : ∀ d : Int, (∀ x : UInt64, ∃ y, f x = .ok y ∧ y.toInt64 = Int64.ofInt (x.toInt64.toInt + d)) →
      (if d = 0 then some s else Op.spanEnds s (s.lo.toInt + d) (s.hi.toInt + d) (some (1, Int64.ofInt d))) = some s' →
      Span.Sound f s s' := by
    intro d he h
    split at h
    · rename_i hd
      exact ident (fun x _ _ => same_word x (by simpa [hd] using he x)) h
    refine spanEnds_sound (F := fun v => v + d) hle h (fun x _ _ => he x)
      (.inl fun _ _ _ _ _ => by omega) fun C D e x _ _ => ?_
    cases e; rw [Int64.ofInt_add, hx, Int64.one_mul]
  have flip : ∀ d : Int, (∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt →
        ∃ y, f x = .ok y ∧ y.toInt64 = Int64.ofInt (d - x.toInt64.toInt)) →
      Op.spanEnds s (d - s.lo.toInt) (d - s.hi.toInt) (some (-1, Int64.ofInt d)) = some s' → Span.Sound f s s' := by
    intro d he h
    refine spanEnds_sound (F := fun v => d - v) hle h he (.inr fun _ _ _ _ _ => by omega) fun C D e x _ _ => ?_
    cases e
    rw [Int64.ofInt_sub, hx, Int64.neg_mul, Int64.one_mul, Int64.sub_eq_add_neg, Int64.add_comm]
  have mono : ∀ g : Int → Int, (∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt →
        ∃ y, f x = .ok y ∧ y.toInt64 = Int64.ofInt (g x.toInt64.toInt)) →
      ((∀ u v, s.lo.toInt ≤ u → u ≤ v → v ≤ s.hi.toInt → g u ≤ g v) ∨
        (∀ u v, s.lo.toInt ≤ u → u ≤ v → v ≤ s.hi.toInt → g v ≤ g u)) →
      Op.spanEnds s (g s.lo.toInt) (g s.hi.toInt)
        (if g s.lo.toInt = g s.hi.toInt then some (0, Int64.ofInt (g s.lo.toInt)) else none) = some s' →
      Span.Sound f s s' := by
    intro g he hm h
    refine spanEnds_sound (F := g) hle h he hm fun C D e x h1 h2 => ?_
    split at e
    case isFalse => cases e
    rename_i hg
    cases e
    have : g x.toInt64.toInt = g s.lo.toInt := by
      rcases hm with hm | hm <;>
      · have := hm _ _ (Int.le_refl _) h1 h2
        have := hm _ _ h1 h2 (Int.le_refl _)
        omega
    simp [this]
  have env : ∀ lo hi : Int64, (∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt →
        ∃ y, f x = .ok y ∧ lo.toInt ≤ y.toInt64.toInt ∧ y.toInt64.toInt ≤ hi.toInt) →
      some ⟨lo, hi, false, none⟩ = some s' → Span.Sound f s s' := by
    intro lo hi he h
    cases h
    refine ⟨fun x h1 h2 => ?_, fun h => by simp at h, fun h => by simp at h, fun _ _ h => by simp at h⟩
    simp only [Int64.le_iff_toInt_le] at h1 h2 ⊢
    exact he x h1 h2
  -- `min`, `max`, and `and`, `or` on 0/1 words
  have least : (∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt →
        ∃ y, f x = .ok y ∧ y.toInt64 = Int64.ofInt (Min.min (Op.i k).toInt x.toInt64.toInt)) →
      (if s.lo.toInt < (Op.i k).toInt ∧ s.hi.toInt ≤ (Op.i k).toInt then some s else
        Op.spanEnds s (Min.min (Op.i k).toInt s.lo.toInt) (Min.min (Op.i k).toInt s.hi.toInt)
          (if (Op.i k).toInt ≤ s.lo.toInt then some (0, Op.i k)
            else if s.hi.toInt ≤ (Op.i k).toInt then some (1, 0) else none)) = some s' → Span.Sound f s s' := by
    intro he h
    split at h
    · refine ident (fun x h1 h2 => same_word x ?_) h
      obtain ⟨y, hy, e⟩ := he x h1 h2
      exact ⟨y, hy, by rwa [show Min.min (Op.i k).toInt x.toInt64.toInt = x.toInt64.toInt by omega] at e⟩
    refine spanEnds_sound (F := fun v => Min.min (Op.i k).toInt v) hle h he (.inl fun u v _ _ _ => by omega)
      fun C D e x h1 h2 => ?_
    split at e
    · cases e
      rw [show Min.min (Op.i k).toInt x.toInt64.toInt = (Op.i k).toInt by omega, Int64.ofInt_toInt]
      simp
    · split at e
      · cases e
        rw [show Min.min (Op.i k).toInt x.toInt64.toInt = x.toInt64.toInt by omega, hx]
        simp
      · cases e
  have most : (∀ x : UInt64, s.lo.toInt ≤ x.toInt64.toInt → x.toInt64.toInt ≤ s.hi.toInt →
        ∃ y, f x = .ok y ∧ y.toInt64 = Int64.ofInt (Max.max (Op.i k).toInt x.toInt64.toInt)) →
      (if (Op.i k).toInt < s.hi.toInt ∧ (Op.i k).toInt ≤ s.lo.toInt then some s else
        Op.spanEnds s (Max.max (Op.i k).toInt s.lo.toInt) (Max.max (Op.i k).toInt s.hi.toInt)
          (if s.hi.toInt ≤ (Op.i k).toInt then some (0, Op.i k)
            else if (Op.i k).toInt ≤ s.lo.toInt then some (1, 0) else none)) = some s' → Span.Sound f s s' := by
    intro he h
    split at h
    · refine ident (fun x h1 h2 => same_word x ?_) h
      obtain ⟨y, hy, e⟩ := he x h1 h2
      exact ⟨y, hy, by rwa [show Max.max (Op.i k).toInt x.toInt64.toInt = x.toInt64.toInt by omega] at e⟩
    refine spanEnds_sound (F := fun v => Max.max (Op.i k).toInt v) hle h he (.inl fun u v _ _ _ => by omega)
      fun C D e x h1 h2 => ?_
    split at e
    · cases e
      rw [show Max.max (Op.i k).toInt x.toInt64.toInt = (Op.i k).toInt by omega, Int64.ofInt_toInt]
      simp
    · split at e
      · cases e
        rw [show Max.max (Op.i k).toInt x.toInt64.toInt = x.toInt64.toInt by omega, hx]
        simp
      · cases e
  -- a comparison: 0/1, monotone in `x`
  have bool : ∀ (b : UInt64 → Bool) (P : Int → Prop) [DecidablePred P],
      (∀ x, f x = .ok (Op.w (b x))) → (∀ x, b x = true ↔ P x.toInt64.toInt) →
      ((∀ u v, u ≤ v → P u → P v) ∨ (∀ u v, u ≤ v → P v → P u)) →
      Op.spanEnds s (if P s.lo.toInt then 1 else 0) (if P s.hi.toInt then 1 else 0)
        (if (if P s.lo.toInt then (1 : Int) else 0) = (if P s.hi.toInt then 1 else 0)
          then some (0, Int64.ofInt (if P s.lo.toInt then 1 else 0)) else none) = some s' → Span.Sound f s s' := by
    intro b P _ he hb hm h
    refine mono (fun v => if P v then 1 else 0) (fun x _ _ => ⟨_, he x, ?_⟩) ?_ h
    · by_cases hp : P x.toInt64.toInt
      · rw [(hb x).2 hp, if_pos hp]; rfl
      · rw [Bool.eq_false_iff.2 (mt (hb x).1 hp), if_neg hp]; rfl
    · refine hm.imp (fun hm u v _ huv _ => ?_) (fun hm u v _ huv _ => ?_) <;>
      · have := hm u v huv
        split <;> split <;> first | omega | (exfalso; apply ‹¬ _›; exact this ‹_›)
  -- `v div c`, monotone by the sign of `c`
  have byK : (Op.i k).toInt ≠ 0 → (∀ x : UInt64, ∃ y, f x = .ok y ∧
        y.toInt64 = Int64.ofInt (x.toInt64.toInt.fdiv (Op.i k).toInt)) →
      (if (Op.i k).toInt = 1 then some s else
        Op.spanEnds s (s.lo.toInt.fdiv (Op.i k).toInt) (s.hi.toInt.fdiv (Op.i k).toInt)
          (if s.lo.toInt.fdiv (Op.i k).toInt = s.hi.toInt.fdiv (Op.i k).toInt
            then some (0, Int64.ofInt (s.lo.toInt.fdiv (Op.i k).toInt)) else none)) = some s' →
      Span.Sound f s s' := by
    intro h0 he h
    split at h
    · rename_i h1
      exact ident (fun x _ _ => same_word x (by simpa only [h1, Int.fdiv_one] using he x)) h
    refine mono (fun v => v.fdiv (Op.i k).toInt) (fun x _ _ => he x) ?_ h
    rcases Int.lt_or_gt_of_ne h0 with hc | hc
    · exact .inr fun u v _ huv _ => (fdiv_mono_left huv).2 hc
    · exact .inl fun u v _ huv _ => (fdiv_mono_left huv).1 hc
  have ofK : (0 < s.lo.toInt ∨ s.hi.toInt < 0) → (∀ x : UInt64, x.toInt64.toInt ≠ 0 → ∃ y, f x = .ok y ∧
        y.toInt64 = Int64.ofInt ((Op.i k).toInt.fdiv x.toInt64.toInt)) →
      Op.spanEnds s ((Op.i k).toInt.fdiv s.lo.toInt) ((Op.i k).toInt.fdiv s.hi.toInt)
        (if (Op.i k).toInt.fdiv s.lo.toInt = (Op.i k).toInt.fdiv s.hi.toInt
          then some (0, Int64.ofInt ((Op.i k).toInt.fdiv s.lo.toInt)) else none) = some s' →
      Span.Sound f s s' := by
    intro h0 he h
    refine mono (fun v => (Op.i k).toInt.fdiv v) (fun x _ _ => he x (by omega)) ?_ h
    -- the same sign of `c` orders every pair of one sign of `v`
    have key : ∀ c u v : Int, u ≤ v → 0 < u ∨ v < 0 →
        (0 ≤ c → c.fdiv v ≤ c.fdiv u) ∧ (c < 0 → c.fdiv u ≤ c.fdiv v) := by
      intro c u v huv hs
      rcases hs with hs | hs
      · exact fdiv_anti_right c hs huv
      · have := fdiv_anti_right (-c) (u := -v) (v := -u) (by omega) (by omega)
        simp only [Int.neg_fdiv_neg] at this
        rcases Int.lt_trichotomy c 0 with hc | rfl | hc
        · exact ⟨fun h => by omega, fun _ => this.1 (by omega)⟩
        · simp
        · exact ⟨fun _ => this.2 (by omega), fun h => by omega⟩
    by_cases hc : 0 ≤ (Op.i k).toInt
    · exact .inr fun u v h1 huv h2 => (key _ u v huv (by omega)).1 hc
    · exact .inl fun u v h1 huv h2 => (key _ u v huv (by omega)).2 (by omega)
  -- `v mod c`
  have modK : (Op.i k).toInt ≠ 0 → (∀ x : UInt64, ∃ y, f x = .ok y ∧
        y.toInt64 = Int64.ofInt (x.toInt64.toInt.fmod (Op.i k).toInt)) →
      (if s.lo.toInt.fdiv (Op.i k).toInt = s.hi.toInt.fdiv (Op.i k).toInt then
        Op.spanEnds s (s.lo.toInt.fmod (Op.i k).toInt) (s.hi.toInt.fmod (Op.i k).toInt)
          (some (1, Int64.ofInt (-((Op.i k).toInt * s.lo.toInt.fdiv (Op.i k).toInt))))
        else if 0 < (Op.i k).toInt then some ⟨0, Int64.ofInt ((Op.i k).toInt - 1), false, none⟩ else none) = some s' →
      Span.Sound f s s' := by
    intro h0 he h
    split at h
    · rename_i hq
      have hv : ∀ v, s.lo.toInt ≤ v → v ≤ s.hi.toInt →
          v.fmod (Op.i k).toInt = v + -((Op.i k).toInt * s.lo.toInt.fdiv (Op.i k).toInt) := by
        intro v h1 h2
        have : v.fdiv (Op.i k).toInt = s.lo.toInt.fdiv (Op.i k).toInt := by
          rcases Int.lt_or_gt_of_ne h0 with hc | hc
          · have := (fdiv_mono_left (c := (Op.i k).toInt) h1).2 hc
            have := (fdiv_mono_left (c := (Op.i k).toInt) h2).2 hc
            omega
          · have := (fdiv_mono_left (c := (Op.i k).toInt) h1).1 hc
            have := (fdiv_mono_left (c := (Op.i k).toInt) h2).1 hc
            omega
        rw [Int.fmod_def, this]; omega
      refine spanEnds_sound (F := fun v => v.fmod (Op.i k).toInt) hle h (fun x _ _ => he x) (.inl ?_) ?_
      · intro u v h1 huv h2
        rw [hv u h1 (by omega), hv v (by omega) h2]; omega
      · intro C D e x h1 h2
        cases e
        rw [hv _ h1 h2, Int64.ofInt_add, hx, Int64.one_mul]
    · split at h
      case isFalse => cases h
      rename_i hc
      have hk2 := Int64.toInt_lt (Op.i k)
      have hb : (Int64.ofInt ((Op.i k).toInt - 1)).toInt = (Op.i k).toInt - 1 :=
        Int64.toInt_ofInt_of_le (by omega) (by omega)
      refine env _ _ (fun x _ _ => ?_) h
      obtain ⟨y, hy, hy'⟩ := he x
      have h1 := Int.fmod_nonneg_of_pos x.toInt64.toInt hc
      have h2 := Int.fmod_lt_of_pos x.toInt64.toInt hc
      have : y.toInt64.toInt = x.toInt64.toInt.fmod (Op.i k).toInt := by
        rw [hy']; exact Int64.toInt_ofInt_of_le (by omega) (by omega)
      exact ⟨y, hy, by rw [this]; exact h1, by rw [this, hb]; omega⟩
  -- a 0/1 word is its value
  have bit : ∀ x : UInt64, 0 ≤ x.toInt64.toInt → x.toInt64.toInt ≤ 1 → x = 0 ∨ x = 1 := by
    intro x h1 h2
    have word : ∀ n : Int, x.toInt64.toInt = n → x = (Int64.ofInt n).toUInt64 := fun n h => by
      rw [← h, Int64.ofInt_toInt, UInt64.toUInt64_toInt64]
    rcases (show x.toInt64.toInt = 0 ∨ x.toInt64.toInt = 1 by omega) with h | h
    · exact .inl (word 0 h)
    · exact .inr (word 1 h)
  -- `x = k` read on the values
  have eqk : ∀ x : UInt64, k = x ↔ x.toInt64.toInt = (Op.i k).toInt := by
    intro x
    refine ⟨fun h => by rw [h]; rfl, fun h => ?_⟩
    have := congrArg Int64.toUInt64 (Int64.toInt_inj.1 h)
    exact this.symm
  have eqw : ∀ x : UInt64,
      (Op.w (k == x)).toInt64 = Int64.ofInt (if x.toInt64.toInt = (Op.i k).toInt then 1 else 0) ∧
        (Op.w (k != x)).toInt64 = Int64.ofInt (if x.toInt64.toInt = (Op.i k).toInt then 0 else 1) := by
    intro x
    by_cases e : k = x
    · rw [if_pos ((eqk x).1 e), if_pos ((eqk x).1 e)]; subst e; simp [Op.w] <;> decide
    · rw [if_neg (mt (eqk x).2 e), if_neg (mt (eqk x).2 e)]; simp [Op.w, e] <;> decide
  -- `x = c`, `x ≠ c`: monotone when `c` is outside `s` or an end of it, else both answers occur
  have same : ∀ yes no : Int, (yes = 1 ∧ no = 0) ∨ (yes = 0 ∧ no = 1) → (∀ x : UInt64, ∃ y, f x = .ok y ∧
        y.toInt64 = Int64.ofInt (if x.toInt64.toInt = (Op.i k).toInt then yes else no)) →
      (if (Op.i k).toInt < s.lo.toInt ∨ s.hi.toInt < (Op.i k).toInt ∨ (Op.i k).toInt = s.lo.toInt ∨
          (Op.i k).toInt = s.hi.toInt then
        Op.spanEnds s (if s.lo.toInt = (Op.i k).toInt then yes else no)
          (if s.hi.toInt = (Op.i k).toInt then yes else no)
          (if (if s.lo.toInt = (Op.i k).toInt then yes else no) = (if s.hi.toInt = (Op.i k).toInt then yes else no)
            then some (0, Int64.ofInt (if s.lo.toInt = (Op.i k).toInt then yes else no)) else none)
        else some ⟨0, 1, false, none⟩) = some s' → Span.Sound f s s' := by
    intro yes no hyn he h
    split at h
    · rename_i hc
      refine mono (fun v => if v = (Op.i k).toInt then yes else no) (fun x _ _ => he x) ?_ h
      have : (Op.i k).toInt ≤ s.lo.toInt ∨ s.hi.toInt ≤ (Op.i k).toInt := by omega
      rcases this with this | this <;> rcases hyn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr fun u v _ _ _ => by split <;> split <;> omega
      · exact .inl fun u v _ _ _ => by split <;> split <;> omega
      · exact .inl fun u v _ _ _ => by split <;> split <;> omega
      · exact .inr fun u v _ _ _ => by split <;> split <;> omega
    · refine env _ _ (fun x _ _ => ?_) h
      obtain ⟨y, hy, hy'⟩ := he x
      refine ⟨y, hy, ?_⟩
      rw [hy']
      rcases hyn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split <;> decide
  unfold Op.span at h
  dsimp only at h
  cases o <;> cases acc <;> dsimp only at h <;> try (cases h; done)
  all_goals simp only [Bool.false_eq_true, if_true, if_false] at hf
  case add.false | add.true =>
    refine shift _ (fun x => ⟨_, hf x, ?_⟩) h
    simp only [UInt64.toInt64_add, Int64.ofInt_add, hx, hc]
    try exact Int64.add_comm _ _
  case sub.false =>
    refine flip _ (fun x _ _ => ⟨_, hf x, ?_⟩) h
    simp only [UInt64.toInt64_sub, Int64.ofInt_sub, hx, hc]
  case sub.true =>
    refine shift (-(Op.i k).toInt) (fun x => ⟨_, hf x, ?_⟩) (by simpa only [Int.sub_eq_add_neg] using h)
    rw [← Int.sub_eq_add_neg, UInt64.toInt64_sub, Int64.ofInt_sub, hx, hc, Int64.ofInt_toInt]
  case mul.false | mul.true =>
    split at h
    · rename_i h1
      have e : k.toInt64 = 1 := by rw [← hk, h1]; rfl
      refine ident (fun x _ _ => same_word x ⟨_, hf x, ?_⟩) h
      rw [hx, UInt64.toInt64_mul, e]
      simp
    refine spanEnds_sound (F := fun v => (Op.i k).toInt * v) hle h (fun x _ _ => ⟨_, hf x, ?_⟩) ?_ ?_
    · simp only [UInt64.toInt64_mul, Int64.ofInt_mul, hx, hc]
      try exact Int64.mul_comm _ _
    · by_cases hc : 0 ≤ (Op.i k).toInt
      · exact .inl fun u v _ huv _ => Int.mul_le_mul_of_nonneg_left huv hc
      · exact .inr fun u v _ huv _ => Int.mul_le_mul_of_nonpos_left (by omega) huv
    · intro C D e x _ _
      cases e
      rw [Int64.ofInt_mul, hx, hk, Int64.add_zero]; rfl
  case first.false => exact const (fun x _ _ => hf x) h
  case first.true => exact ident (fun x _ _ => hf x) h
  case last.false => exact ident (fun x _ _ => hf x) h
  case last.true => exact const (fun x _ _ => hf x) h
  case neg.false =>
    refine flip _ (fun x _ _ => ⟨_, hf x, ?_⟩) h
    rw [UInt64.toInt64_sub, Int64.ofInt_sub, hx]; rfl
  case abs.false =>
    have neg : ∀ x : UInt64, (0 - x).toInt64 = Int64.ofInt (0 - x.toInt64.toInt) := fun x => by
      rw [UInt64.toInt64_sub, Int64.ofInt_sub, hx]; rfl
    have ev : ∀ x : UInt64, f x = .ok (if x.toInt64.toInt < 0 then 0 - x else x) := fun x => by
      rw [hf x]; simp only [Op.eval, Op.i, Int64.lt_iff_toInt_lt]; rfl
    split at h
    · refine ident (fun x _ _ => ?_) h
      rw [ev, if_neg (by omega)]
    · split at h
      · refine flip _ (fun x _ _ => ⟨_, ev x, ?_⟩) h
        split
        · exact neg x
        · rw [show 0 - x.toInt64.toInt = x.toInt64.toInt by omega, hx]
      · split at h
        case isFalse => cases h
        rename_i hmin
        have hm : Int64.minValue.toInt = -2 ^ 63 := Int64.toInt_minValue
        have hH := Int64.toInt_lt s.hi
        have hb : (Int64.ofInt (Max.max (-s.lo.toInt) s.hi.toInt)).toInt = Max.max (-s.lo.toInt) s.hi.toInt :=
          Int64.toInt_ofInt_of_le (by omega) (by omega)
        refine env _ _ (fun x h1 h2 => ⟨_, ev x, ?_⟩) h
        rw [hb, show (0 : Int64).toInt = 0 from rfl]
        split
        · have : (0 - x).toInt64.toInt = -x.toInt64.toInt := by
            rw [neg, Int.zero_sub]; exact Int64.toInt_ofInt_of_le (by omega) (by omega)
          omega
        · omega
  case min.false | min.true =>
    refine least (fun x _ _ => ⟨_, hf x, ?_⟩) h
    simp only [Op.i, Int64.lt_iff_toInt_lt]
    split <;> first
      | rw [show Min.min k.toInt64.toInt x.toInt64.toInt = x.toInt64.toInt by omega, hx]
      | rw [show Min.min k.toInt64.toInt x.toInt64.toInt = k.toInt64.toInt by omega, Int64.ofInt_toInt]
  case max.false | max.true =>
    refine most (fun x _ _ => ⟨_, hf x, ?_⟩) h
    simp only [Op.i, Int64.lt_iff_toInt_lt]
    split <;> first
      | rw [show Max.max k.toInt64.toInt x.toInt64.toInt = x.toInt64.toInt by omega, hx]
      | rw [show Max.max k.toInt64.toInt x.toInt64.toInt = k.toInt64.toInt by omega, Int64.ofInt_toInt]
  case lt.false =>
    exact bool _ (fun v => (Op.i k).toInt < v) (fun x => hf x)
      (fun x => by simp [Op.i, Int64.lt_iff_toInt_lt]) (.inl fun _ _ _ _ => by omega) h
  case gt.true =>
    exact bool _ (fun v => (Op.i k).toInt < v) (fun x => hf x)
      (fun x => by simp [Op.i, Int64.lt_iff_toInt_lt]) (.inl fun _ _ _ _ => by omega) h
  case lt.true =>
    exact bool _ (fun v => v < (Op.i k).toInt) (fun x => hf x)
      (fun x => by simp [Op.i, Int64.lt_iff_toInt_lt]) (.inr fun _ _ _ _ => by omega) h
  case gt.false =>
    exact bool _ (fun v => v < (Op.i k).toInt) (fun x => hf x)
      (fun x => by simp [Op.i, Int64.lt_iff_toInt_lt]) (.inr fun _ _ _ _ => by omega) h
  case le.false =>
    exact bool _ (fun v => (Op.i k).toInt ≤ v) (fun x => hf x)
      (fun x => by simp [Op.i, Int64.le_iff_toInt_le]) (.inl fun _ _ _ _ => by omega) h
  case ge.true =>
    exact bool _ (fun v => (Op.i k).toInt ≤ v) (fun x => hf x)
      (fun x => by simp [Op.i, Int64.le_iff_toInt_le]) (.inl fun _ _ _ _ => by omega) h
  case le.true =>
    exact bool _ (fun v => v ≤ (Op.i k).toInt) (fun x => hf x)
      (fun x => by simp [Op.i, Int64.le_iff_toInt_le]) (.inr fun _ _ _ _ => by omega) h
  case ge.false =>
    exact bool _ (fun v => v ≤ (Op.i k).toInt) (fun x => hf x)
      (fun x => by simp [Op.i, Int64.le_iff_toInt_le]) (.inr fun _ _ _ _ => by omega) h
  case eq.false => exact same 1 0 (by omega) (fun x => ⟨_, hf x, (eqw x).1⟩) h
  case eq.true =>
    exact same 1 0 (by omega) (fun x => ⟨_, hf x, by simpa [Op.eval, BEq.comm] using (eqw x).1⟩) h
  case ne.false => exact same 0 1 (by omega) (fun x => ⟨_, hf x, (eqw x).2⟩) h
  case ne.true =>
    exact same 0 1 (by omega) (fun x => ⟨_, hf x, by simpa [Op.eval, bne, BEq.comm] using (eqw x).2⟩) h
  case and.false | and.true =>
    split at h
    · rename_i h1
      have e : k = 0xffffffffffffffff := by
        have : k.toInt64 = -1 := by rw [← hk, h1]; rfl
        rw [← UInt64.toUInt64_toInt64 k, this]; rfl
      refine ident (fun x _ _ => (hf x).trans (congrArg Except.ok ?_)) h
      subst e
      exact UInt64.toBitVec_inj.1 (by first | exact BitVec.allOnes_and | exact BitVec.and_allOnes)
    split at h
    case isFalse => cases h
    rename_i hb
    refine least (fun x h1 h2 => ⟨_, hf x, ?_⟩) h
    rcases bit x (by omega) (by omega) with rfl | rfl <;>
      rcases bit k (by simp only [Op.i] at hb; omega) (by simp only [Op.i] at hb; omega) with rfl | rfl <;> decide
  case or.false | or.true =>
    split at h
    · rename_i h1
      have e : k = 0 := by
        have : k.toInt64 = 0 := by rw [← hk, h1]; rfl
        rw [← UInt64.toUInt64_toInt64 k, this]; rfl
      refine ident (fun x _ _ => (hf x).trans (congrArg Except.ok ?_)) h
      subst e
      simp
    split at h
    case isFalse => cases h
    rename_i hb
    refine most (fun x h1 h2 => ⟨_, hf x, ?_⟩) h
    rcases bit x (by omega) (by omega) with rfl | rfl <;>
      rcases bit k (by simp only [Op.i] at hb; omega) (by simp only [Op.i] at hb; omega) with rfl | rfl <;> decide
  case not.false =>
    split at h
    case isFalse => cases h
    rename_i hb
    refine flip _ (fun x h1 h2 => ⟨_, hf x, ?_⟩) h
    rcases bit x (by omega) (by omega) with rfl | rfl <;> decide
  case div.true =>
    split at h
    · cases h
    rename_i h0
    have : k ≠ 0 := fun e => h0 (by rw [e]; rfl)
    refine byK h0 (fun x => ⟨_, (hf x).trans (if_neg (by simpa using this)), ?_⟩) h
    rfl
  case rdiv.false =>
    split at h
    · cases h
    rename_i h0
    have : k ≠ 0 := fun e => h0 (by rw [e]; rfl)
    refine byK h0 (fun x => ⟨_, (hf x).trans (if_neg (by simpa using this)), ?_⟩) h
    rfl
  case div.false =>
    split at h
    case isFalse => cases h
    rename_i h0
    refine ofK h0 (fun x hx0 => ?_) h
    have : x ≠ 0 := fun e => hx0 (by rw [e]; rfl)
    exact ⟨_, (hf x).trans (if_neg (by simpa using this)), rfl⟩
  case rdiv.true =>
    split at h
    case isFalse => cases h
    rename_i h0
    refine ofK h0 (fun x hx0 => ?_) h
    have : x ≠ 0 := fun e => hx0 (by rw [e]; rfl)
    exact ⟨_, (hf x).trans (if_neg (by simpa using this)), rfl⟩
  case mod.true =>
    split at h
    · cases h
    rename_i h0
    have : k ≠ 0 := fun e => h0 (by rw [e]; rfl)
    refine modK h0 (fun x => ⟨_, (hf x).trans (if_neg (by simpa using this)), ?_⟩) h
    rfl
  case rmod.false =>
    split at h
    · cases h
    rename_i h0
    have : k ≠ 0 := fun e => h0 (by rw [e]; rfl)
    refine modK h0 (fun x => ⟨_, (hf x).trans (if_neg (by simpa using this)), ?_⟩) h
    rfl
  case cast.false u t =>
    split at h
    case h_2 => cases h
    rename_i a m a' m' hu ht
    split at h
    case isFalse => cases h
    rename_i hb
    refine ident (fun x h1 h2 => ?_) h
    rw [hf x]
    simp only [Op.eval]
    rw [castWord_id hu ht (x := x) ⟨by omega, by omega⟩]

/-- The steps of a chain compose: `chainSpan` is the span of `chain`. -/
theorem chainSpan_sound {c : List (Op × UInt64)} {s t : Span} (hle : s.lo ≤ s.hi) (h : chainSpan c s = some t) :
    Span.Sound (chain c) s t := by
  induction c generalizing s with
  | nil =>
    cases h
    refine ⟨fun x h1 h2 => ⟨x, rfl, h1, h2⟩, fun he => ⟨he, .inl fun x x' y y' _ hxx _ hy hy' => ?_⟩,
      fun _ => ⟨_, _, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, fun c d hcd => ⟨c, d, 1, 0, hcd, by simp, by simp,
        fun x _ _ => ⟨x, rfl, by simp⟩⟩⟩
    cases hy; cases hy'; exact hxx
  | cons p c ih =>
    rw [chainSpan, List.foldlM_cons] at h
    obtain ⟨m, hm, ht⟩ := Option.bind_eq_some_iff.1 h
    have hf := Op.span_sound hle hm
    simp only [Bool.false_eq_true, if_false] at hf
    have hstep : ∀ x y, p.1.eval p.2 x = .ok y → chain (p :: c) x = chain c y := fun x y e => by
      rw [chain, List.foldlM_cons, e]; rfl
    have hmle : m.lo ≤ m.hi := by
      obtain ⟨y, -, h1, h2⟩ := hf.mem s.lo.toUInt64 (by simp)
        (by simpa using hle)
      rw [Int64.le_iff_toInt_le] at h1 h2 ⊢; omega
    have hg := ih hmle ht
    -- a chain on a word of `s` is the rest of the chain on the first step's answer, a word of `m`
    have via : ∀ x : UInt64, s.lo ≤ x.toInt64 → x.toInt64 ≤ s.hi → ∃ y, p.1.eval p.2 x = .ok y ∧
        m.lo ≤ y.toInt64 ∧ y.toInt64 ≤ m.hi ∧ chain (p :: c) x = chain c y := fun x h1 h2 => by
      obtain ⟨y, hy, h3, h4⟩ := hf.mem x h1 h2
      exact ⟨y, hy, h3, h4, hstep _ _ hy⟩
    refine ⟨fun x h1 h2 => ?_, fun he => ?_, fun he => ?_, fun C D hCD => ?_⟩
    · obtain ⟨y, -, h3, h4, e⟩ := via x h1 h2
      rw [e]; exact hg.mem y h3 h4
    · obtain ⟨hme, gm⟩ := hg.mono he
      obtain ⟨hse, fm⟩ := hf.mono hme
      refine ⟨hse, ?_⟩
      -- the two directions compose as signs do
      have comp : ∀ x x' z z' : UInt64, s.lo ≤ x.toInt64 → x.toInt64 ≤ x'.toInt64 → x'.toInt64 ≤ s.hi →
          chain (p :: c) x = .ok z → chain (p :: c) x' = .ok z' → ∃ y y', p.1.eval p.2 x = .ok y ∧
          p.1.eval p.2 x' = .ok y' ∧ m.lo ≤ y.toInt64 ∧ y.toInt64 ≤ m.hi ∧ m.lo ≤ y'.toInt64 ∧
          y'.toInt64 ≤ m.hi ∧ chain c y = .ok z ∧ chain c y' = .ok z' := by
        intro x x' z z' h1 h2 h3 hz hz'
        have b1 : x.toInt64 ≤ s.hi := by rw [Int64.le_iff_toInt_le] at h2 h3 ⊢; omega
        have b2 : s.lo ≤ x'.toInt64 := by rw [Int64.le_iff_toInt_le] at h1 h2 ⊢; omega
        obtain ⟨y, hy, a1, a2, e⟩ := via x h1 b1
        obtain ⟨y', hy', a3, a4, e'⟩ := via x' b2 h3
        exact ⟨y, y', hy, hy', a1, a2, a3, a4, e ▸ hz, e' ▸ hz'⟩
      rcases fm with fm | fm <;> rcases gm with gm | gm
      · refine .inl fun x x' z z' h1 h2 h3 hz hz' => ?_
        obtain ⟨y, y', hy, hy', a1, a2, a3, a4, e, e'⟩ := comp x x' z z' h1 h2 h3 hz hz'
        exact gm y y' z z' a1 (fm x x' y y' h1 h2 h3 hy hy') a4 e e'
      · refine .inr fun x x' z z' h1 h2 h3 hz hz' => ?_
        obtain ⟨y, y', hy, hy', a1, a2, a3, a4, e, e'⟩ := comp x x' z z' h1 h2 h3 hz hz'
        exact gm y y' z z' a1 (fm x x' y y' h1 h2 h3 hy hy') a4 e e'
      · refine .inr fun x x' z z' h1 h2 h3 hz hz' => ?_
        obtain ⟨y, y', hy, hy', a1, a2, a3, a4, e, e'⟩ := comp x x' z z' h1 h2 h3 hz hz'
        exact gm y' y z' z a3 (fm x x' y y' h1 h2 h3 hy hy') a2 e' e
      · refine .inl fun x x' z z' h1 h2 h3 hz hz' => ?_
        obtain ⟨y, y', hy, hy', a1, a2, a3, a4, e, e'⟩ := comp x x' z z' h1 h2 h3 hz hz'
        exact gm y' y z' z a3 (fm x x' y y' h1 h2 h3 hy hy') a2 e' e
    · have hme := (hg.mono he).1
      obtain ⟨y, z, hy, hz, hyz⟩ := hf.ends hme
      obtain ⟨u, v, hu, hv, huv⟩ := hg.ends he
      have word : ∀ (y : UInt64) (a : Int64), y.toInt64 = a → y = a.toUInt64 := fun y a e => by
        rw [← e, UInt64.toUInt64_toInt64]
      rw [hstep _ _ hy, hstep _ _ hz]
      rcases hyz with ⟨a, b⟩ | ⟨a, b⟩
      · rw [word _ _ a, word _ _ b]; exact ⟨u, v, hu, hv, huv⟩
      · rw [word _ _ a, word _ _ b]; exact ⟨v, u, hv, hu, huv.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩⟩
    · obtain ⟨c₁, d₁, C₂, D₂, hmaff, rfl, rfl, g⟩ := hg.aff C D hCD
      obtain ⟨c₀, d₀, C₁, D₁, hsaff, rfl, rfl, f⟩ := hf.aff _ _ hmaff
      refine ⟨c₀, d₀, C₂ * C₁, C₂ * D₁ + D₂, hsaff, by rw [Int64.mul_assoc],
        by rw [Int64.mul_add, Int64.mul_assoc, Int64.add_assoc], fun x h1 h2 => ?_⟩
      obtain ⟨y, hy, a1, a2, e⟩ := via x h1 h2
      obtain ⟨y', hy', f'⟩ := f x h1 h2
      rw [hy] at hy'; cases hy'
      obtain ⟨z, hz, g'⟩ := g y a1 a2
      exact ⟨z, e.trans hz, by rw [g', f', Int64.mul_add, Int64.mul_assoc, Int64.add_assoc]⟩

/-- `min`, `max` of a list answer one of its elements. -/
theorem foldl_select {α : Type} {op : α → α → α} (h : ∀ a b, op a b = a ∨ op a b = b) (l : List α) (a : α) :
    l.foldl op a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have := ih (op a b)
    rcases h a b with e | e <;> rw [e] at this <;> simp only [List.foldl_cons, e, List.mem_cons] at this ⊢
    · exact this.imp id .inr
    · exact .inr this

/-- An element that bounds the rest is the fold's answer. -/
theorem foldl_extremes {a m : Int64} {l : List Int64} (hm : m ∈ a :: l) :
    ((∀ y ∈ a :: l, m ≤ y) → l.foldl min a = m) ∧ ((∀ y ∈ a :: l, y ≤ m) → l.foldl max a = m) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> apply Int64.toInt_inj.1
  · have h1 := Int64.le_iff_toInt_le.1 (h _ (foldl_select (op := min) (fun a b => by
      show (if a ≤ b then a else b) = a ∨ (if a ≤ b then a else b) = b
      split <;> simp) l a))
    have h2 := Rel.Verify.foldl_min_le l a
    rcases List.mem_cons.1 hm with rfl | hm
    · omega
    · have := h2.2 _ hm; omega
  · have h1 := Int64.le_iff_toInt_le.1 (h _ (foldl_select (op := max) (fun a b => by
      show (if a ≤ b then b else a) = a ∨ (if a ≤ b then b else a) = b
      split <;> simp) l a))
    have h2 := Rel.Verify.le_foldl_max l a
    rcases List.mem_cons.1 hm with rfl | hm
    · omega
    · have := h2.2 _ hm; omega

/-- **A monotone sequence has its extremes at its ends**, rising or falling. -/
theorem extremes_of_monotone (a : Int64) (l : List Int64)
    (h : (a :: l).Pairwise (· ≤ ·) ∨ (a :: l).Pairwise (fun x y => y ≤ x)) :
    l.foldl min a = min a ((a :: l).getLast (List.cons_ne_nil _ _)) ∧
      l.foldl max a = max a ((a :: l).getLast (List.cons_ne_nil _ _)) := by
  have hz := List.getLast_mem (List.cons_ne_nil a l)
  have split := List.dropLast_concat_getLast (List.cons_ne_nil a l)
  generalize (a :: l).getLast (List.cons_ne_nil _ _) = z at hz split ⊢
  -- every element is before the last one, and after the first
  have first : ∀ R : Int64 → Int64 → Prop, (∀ x, R x x) → (a :: l).Pairwise R → ∀ y ∈ a :: l, R a y ∧ R y z := by
    intro R refl hp y hy
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact refl _
      · exact (List.pairwise_cons.1 hp).1 _ hy
    · rw [← split] at hp hy
      rcases List.mem_append.1 hy with hy | hy
      · exact (List.pairwise_append.1 hp).2.2 _ hy _ (List.mem_singleton.2 rfl)
      · rw [List.mem_singleton.1 hy]; exact refl _
  have ha : a ∈ a :: l := List.mem_cons_self
  have le : ∀ x : Int64, x ≤ x := fun x => Int64.le_iff_toInt_le.2 (Int.le_refl _)
  rcases h with h | h
  · have h := first _ le h
    have haz : a ≤ z := (h a ha).2
    rw [show min a z = a from if_pos haz, show max a z = z from if_pos haz]
    exact ⟨(foldl_extremes ha).1 fun y hy => (h y hy).1, (foldl_extremes hz).2 fun y hy => (h y hy).2⟩
  · have h := first (fun x y => y ≤ x) le h
    have hza : z ≤ a := (h a ha).2
    have e1 : min a z = z := by
      show (if a ≤ z then a else z) = z
      split
      · rename_i haz
        rw [Int64.le_iff_toInt_le] at haz hza
        exact Int64.toInt_inj.1 (by omega)
      · rfl
    have e2 : max a z = a := by
      show (if a ≤ z then z else a) = a
      split
      · rename_i haz
        rw [Int64.le_iff_toInt_le] at haz hza
        exact Int64.toInt_inj.1 (by omega)
      · rfl
    rw [e1, e2]
    exact ⟨(foldl_extremes hz).1 fun y hy => (h y hy).2, (foldl_extremes ha).2 fun y hy => (h y hy).1⟩

/-- **The image of a block's metadata is the metadata of the block's image**: where `chainSpan` is exact on a block's
`(base, maxv)`, the `Coc.blockOf` of the chain's output (8-byte words, as `kscan` writes them) has `s`'s ends and
their width, and its `bsum` is `c·bsum + d·nb`. `bsum` skips `sumNul`, so that formula needs no input element at it. -/
theorem blockOf_chain {c : List (Op × UInt64)} {B w n b : Nat} {x y : ByteArray} {s : Span} (hB : 0 < B)
    (hb : b * B < n)
    (hs : chainSpan c ⟨(Coc.blockOf B 1 w n b x).1, (Coc.blockOf B 1 w n b x).2.1, true, some (1, 0)⟩ = some s)
    (he : s.exact)
    (hy : ∀ i, b * B ≤ i → i < min (b * B + B) n →
      chain c (Coc.keyAt w x i).toUInt64 = .ok (Coc.keyAt 8 y i).toUInt64) :
    (Coc.blockOf B 1 8 n b y).1 = s.lo ∧ (Coc.blockOf B 1 8 n b y).2.1 = s.hi ∧
      (Coc.blockOf B 1 8 n b y).2.2.2 = Rel.Column.widthFor (s.hi - s.lo).toUInt64.toNat ∧
      ∀ cc d, s.aff = some (cc, d) → s.lo ≠ Int64.minValue →
        (∀ i, b * B ≤ i → i < min (b * B + B) n → (Coc.keyAt w x i).toUInt64 ≠ Coc.sumNul w) →
        (Coc.blockOf B 1 8 n b y).2.2.1 =
          cc.toUInt64 * (Coc.blockOf B 1 w n b x).2.2.1 + d.toUInt64 * UInt64.ofNat (min (b * B + B) n - b * B) := by
  have hcnt : 0 < min (b * B + B) n - b * B := by omega
  -- the block as the list of its keys
  have shape : ∀ (w : Nat) (x : ByteArray), ∃ ks : List Int64,
      ks = (List.range (min (b * B + B) n - b * B)).map (fun j => Coc.keyAt w x (b * B + j)) ∧
      Coc.keyAt w x (b * B) ∈ ks ∧
      (Coc.blockOf B 1 w n b x).1 = ks.foldl min (Coc.keyAt w x (b * B)) ∧
      (Coc.blockOf B 1 w n b x).2.1 = ks.foldl max (Coc.keyAt w x (b * B)) ∧
      (Coc.blockOf B 1 w n b x).2.2.1 = ks.foldl (fun acc k =>
        if k.toUInt64 == Coc.sumNul w then acc else acc + k.toUInt64) 0 ∧
      (Coc.blockOf B 1 w n b x).2.2.2 = Rel.Column.widthFor
        ((Coc.blockOf B 1 w n b x).2.1 - (Coc.blockOf B 1 w n b x).1).toUInt64.toNat := by
    intro w x
    refine ⟨_, rfl, List.mem_map.2 ⟨0, List.mem_range.2 hcnt, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Coc.blockOf, ← Array.foldl_toList, Array.toList_map, Array.toList_range, UInt64.toNat_one, Nat.div_one,
        Rel.Verify.least_false, Rel.Verify.most_false]
  obtain ⟨ks, hks, h0, e1, e2, e3, -⟩ := shape w x
  obtain ⟨ks', hks', h0', f1, f2, f3, f4⟩ := shape 8 y
  have mem : ∀ k, k ∈ Coc.keyAt w x (b * B) :: ks → k ∈ ks := fun k hk =>
    (List.mem_cons.1 hk).elim (fun e => e ▸ h0) id
  have mnmem : (Coc.blockOf B 1 w n b x).1 ∈ ks := by
    rw [e1]; exact mem _ (foldl_select (op := min) (fun a b => by
      show (if a ≤ b then a else b) = a ∨ (if a ≤ b then a else b) = b
      split <;> simp) _ _)
  have mxmem : (Coc.blockOf B 1 w n b x).2.1 ∈ ks := by
    rw [e2]; exact mem _ (foldl_select (op := max) (fun a b => by
      show (if a ≤ b then b else a) = a ∨ (if a ≤ b then b else a) = b
      split <;> simp) _ _)
  have bounds : ∀ k ∈ ks, (Coc.blockOf B 1 w n b x).1 ≤ k ∧ k ≤ (Coc.blockOf B 1 w n b x).2.1 := fun k hk => by
    rw [e1, e2, Int64.le_iff_toInt_le, Int64.le_iff_toInt_le]
    exact ⟨(Rel.Verify.foldl_min_le _ _).2 _ hk, (Rel.Verify.le_foldl_max _ _).2 _ hk⟩
  have sound := chainSpan_sound (t := s)
    (s := ⟨(Coc.blockOf B 1 w n b x).1, (Coc.blockOf B 1 w n b x).2.1, true, some (1, 0)⟩) (bounds _ mnmem).2 hs
  -- position `j` of the block: the output key is the chain of the input key
  have at_ : ∀ j, j < min (b * B + B) n - b * B →
      chain c (Coc.keyAt w x (b * B + j)).toUInt64 = .ok (Coc.keyAt 8 y (b * B + j)).toUInt64 :=
    fun j hj => hy _ (by omega) (by omega)
  have inx : ∀ j, j < min (b * B + B) n - b * B → Coc.keyAt w x (b * B + j) ∈ ks := fun j hj => by
    rw [hks]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  have iny : ∀ j, j < min (b * B + B) n - b * B → Coc.keyAt 8 y (b * B + j) ∈ ks' := fun j hj => by
    rw [hks']; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  have range : ∀ k ∈ ks', s.lo ≤ k ∧ k ≤ s.hi := by
    intro k hk
    rw [hks'] at hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    rw [List.mem_range] at hj
    have hb := bounds _ (inx j hj)
    obtain ⟨z, hz, h⟩ := sound.mem (Coc.keyAt w x (b * B + j)).toUInt64 (by simpa using hb.1) (by simpa using hb.2)
    rw [at_ j hj] at hz; cases hz
    simpa using h
  -- the ends of `s` are the images of the block's `min` and `max`, so both occur
  have image : ∀ k ∈ ks, ∀ z : UInt64, chain c k.toUInt64 = .ok z → z.toInt64 ∈ ks' := by
    intro k hk z hz
    rw [hks] at hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    rw [List.mem_range] at hj
    rw [at_ j hj] at hz; cases hz
    simpa using iny j hj
  obtain ⟨u, v, hu, hv, huv⟩ := sound.ends he
  have hu' := image _ mnmem u hu
  have hv' := image _ mxmem v hv
  have occ : s.lo ∈ ks' ∧ s.hi ∈ ks' := by
    rcases huv with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at hu' <;> rw [b] at hv'
    · exact ⟨hu', hv'⟩
    · exact ⟨hv', hu'⟩
  have o1 : (Coc.blockOf B 1 8 n b y).1 = s.lo := by
    rw [f1]
    exact (foldl_extremes (.tail _ occ.1)).1 fun k hk =>
      (range k ((List.mem_cons.1 hk).elim (fun e => e ▸ h0') id)).1
  have o2 : (Coc.blockOf B 1 8 n b y).2.1 = s.hi := by
    rw [f2]
    exact (foldl_extremes (.tail _ occ.2)).2 fun k hk =>
      (range k ((List.mem_cons.1 hk).elim (fun e => e ▸ h0') id)).2
  refine ⟨o1, o2, by rw [f4, o1, o2], fun cc d haff hlo hnul => ?_⟩
  obtain ⟨c₀, d₀, C, D, h1, rfl, rfl, aff⟩ := sound.aff cc d haff
  cases h1
  simp only [Int64.mul_one, Int64.mul_zero, Int64.zero_add]
  -- no output key is skipped: all are at least `s.lo`, above the 8-byte null
  have keep : ∀ k ∈ ks', (k.toUInt64 == Coc.sumNul 8) = false := by
    intro k hk
    rw [beq_eq_false_iff_ne]
    intro e
    have e8 : Coc.sumNul 8 = Int64.minValue.toUInt64 := by decide
    have : k = Int64.minValue := by simpa using congrArg UInt64.toInt64 (e.trans e8)
    have h := (range k hk).1
    rw [this, Int64.le_iff_toInt_le] at h
    have := Int64.minValue_le_toInt s.lo
    exact hlo (Int64.toInt_inj.1 (by omega))
  have sum : ∀ js : List Nat, (∀ j ∈ js, j < min (b * B + B) n - b * B) → ∀ a m : UInt64,
      (js.map fun j => Coc.keyAt 8 y (b * B + j)).foldl
          (fun acc k => if k.toUInt64 == Coc.sumNul 8 then acc else acc + k.toUInt64)
          (C.toUInt64 * a + D.toUInt64 * m) =
        C.toUInt64 * (js.map fun j => Coc.keyAt w x (b * B + j)).foldl
          (fun acc k => if k.toUInt64 == Coc.sumNul w then acc else acc + k.toUInt64) a +
        D.toUInt64 * (m + UInt64.ofNat js.length) := by
    intro js
    induction js with
    | nil => simp
    | cons j js ih =>
      intro hj a m
      have hj0 := hj j List.mem_cons_self
      have hb := bounds _ (inx j hj0)
      have hx : ((Coc.keyAt w x (b * B + j)).toUInt64 == Coc.sumNul w) = false :=
        beq_eq_false_iff_ne.2 (hnul _ (by omega) (by omega))
      have step : (Coc.keyAt 8 y (b * B + j)).toUInt64 =
          C.toUInt64 * (Coc.keyAt w x (b * B + j)).toUInt64 + D.toUInt64 := by
        obtain ⟨z, hz, h⟩ := aff (Coc.keyAt w x (b * B + j)).toUInt64 (by simpa using hb.1) (by simpa using hb.2)
        rw [at_ j hj0] at hz; cases hz
        simp only [Int64.toInt64_toUInt64] at h
        rw [h]; rfl
      simp only [List.map_cons, List.foldl_cons, keep _ (iny j hj0), hx, Bool.false_eq_true, if_false]
      have next : C.toUInt64 * a + D.toUInt64 * m + (Coc.keyAt 8 y (b * B + j)).toUInt64 =
          C.toUInt64 * (a + (Coc.keyAt w x (b * B + j)).toUInt64) + D.toUInt64 * (m + 1) := by
        rw [step, UInt64.mul_add, UInt64.mul_add, UInt64.mul_one]; ac_rfl
      rw [next, ih (fun j h => hj j (List.mem_cons_of_mem _ h)), List.length_cons, UInt64.ofNat_add,
        show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc m, UInt64.add_comm 1]
  have := sum (List.range (min (b * B + B) n - b * B)) (fun j h => List.mem_range.1 h) 0 0
  rw [← hks, ← hks', show C.toUInt64 * 0 + D.toUInt64 * 0 = 0 by simp, ← e3, ← f3] at this
  simpa using this

end Rel.Kernel

