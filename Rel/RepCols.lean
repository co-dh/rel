module

public import Rel.Run.Cols
public import Rel.Run.SetOps
public import Rel.RepCanon
public import Rel.RepTree
public import Rel.KernelSpec.Closure

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The laws of the column helpers of `Rel/Run/Cols.lean` (`colConst`, `colMap`, `colPrefix`, `shiftCol`, CONCAT), on
the words `Enc.raw` reads, from the five kernels' laws. -/

namespace Rel
open  Rel.Kernel Rel.Verify Enc

/-- `kscan` at `i64` writes its words as they are: the cut to `8 * 8` bits is the identity. -/
private theorem mod_i64 (v : UInt64) : UInt64.ofNat (v.toNat % 2 ^ (if QAtomicType.i64 = .u1 then 1 else 8 * 8)) = v := by
  simp only [if_neg (by decide : QAtomicType.i64 ≠ .u1)]; exact ofNat_toNat_mod64 v

/-- **`colPrefix op n a` is the running fold of `op` from `0`**: row `i` is `op` of row `i - 1` (`0` at row `0`) and
`a[i]`. -/
theorem colPrefix_raw {op : Op} {n : USize} {a e : Enc} (h : colPrefix op n a = .ok e) (ho : op ≠ .first := by decide)
    (hn : op ≠ .null := by decide) (hF : op.nulFold = none ∨ hasNul a = false := by nulfree) :
    (raw .i64 n a).size = n.toNat ∧ (raw .i64 n e).size = n.toNat ∧ ∀ i < n.toNat,
      op.eval (if i = 0 then 0 else (raw .i64 n e)[i - 1]?.getD 0) ((raw .i64 n a)[i]?.getD 0) =
        .ok ((raw .i64 n e)[i]?.getD 0) := by
  unfold colPrefix at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i z hz
  split at h; · cases h
  rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  obtain ⟨-, hxs, c, cs, hc, out, hout, he, -, hrow⟩ :=
    raw_kscan op hn false .i64 .i64 8 rfl n z [(n, z), (n, a)] r (kscanStream_ne ho _ _ _) (colPrefix_hF hz hF) hr
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
  simp only [Bool.false_eq_true, ↓reduceIte, mod_i64, Array.map_id'] at he hrow
  have hz0 := colConst_raw hz
  have hzs := colConst_u1 hz
  refine ⟨(hxs (n, a) (by simp)).2, by rw [he, hout], fun i hi => ?_⟩
  have := hrow i (by rw [hout]; exact hi)
  simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, hzs i hi, hz0,
    Array.getElem?_replicate, if_pos hi, Option.getD_some] at this
  rw [he]
  simp only [Array.getElem?_eq_getElem (show i < out.size by omega), Option.getD_some]
  rw [← this]
  by_cases h0 : i = 0
  · subst h0; simp only [Nat.lt_irrefl, false_and, ↓reduceIte]
    cases op.eval 0 ((raw .i64 n a)[0]?.getD 0) <;> rfl
  · simp only [if_neg h0, show 0 < i by omega, true_and, show UInt64.ofNat (UInt64.toNat 0 % 2) = 0 from rfl,
      ↓reduceIte]
    cases op.eval (out[i - 1]?.getD 0) ((raw .i64 n a)[i]?.getD 0) <;> rfl

/-- **`colMap op n a b` is `op` row by row**: both arguments hold `n` words, and row `i` of the answer is
`op.eval a[i] b[i]`. -/
theorem colMap_raw {op : Op} {n : USize} {a b e : Enc} {s : QAtomicType}
    (h : colMap op n a b .i64 s = .ok e) (hk : kscanStream op [(n, a), (n, b)] [] [] = false := by lockstep)
    (hn : op ≠ .null := by decide)
    (hF : op.nulFold = none ∨ ∀ p ∈ [(n, a), (n, b)], hasNul p.2 = false := by nulfree) :
    (raw s n a).size = n.toNat ∧ (raw s n b).size = n.toNat ∧ (raw .i64 n e).size = n.toNat ∧
      ∀ i < n.toNat, op.eval ((raw s n a)[i]?.getD 0) ((raw s n b)[i]?.getD 0) = .ok ((raw .i64 n e)[i]?.getD 0) := by
  obtain ⟨ha, hb, hs, hr⟩ := colMap_chain h hk hn hF
  refine ⟨ha, hb, hs, fun i hi => ?_⟩
  obtain ⟨x, y, v, w, hx, hy, hv, hw, ho⟩ := hr i hi
  cases hx; cases hy; cases hw
  simp only [ho, Option.getD_some, if_neg (by decide : QAtomicType.i64 ≠ .u1)]; exact hv

/-- **A map of one column through a post chain** at any answer type `t`: word `i` of the answer is `chain post` of
word `i` of `a`, a boolean answer's cut to its bit (`colMap_chain` at `.first` and no `pre`). -/
theorem colMap_first_chain {t s : QAtomicType} {n : USize} {a o : Enc} {post : List (Op × UInt64)}
    (h : colMap .first n a a t s [] post = .ok o) (i : Nat) (hi : i < n.toNat)
    (hs : kscanStream .first [(n, a), (n, a)] [] post = false := by lockstep) : ∃ w,
      chain post ((raw s n a)[i]?.getD 0) = .ok w ∧ (raw .i64 n o)[i]? = some (if t = .u1 then w % 2 else w) := by
  obtain ⟨x, y, v, w, hx, -, hv, hw, ho⟩ := (colMap_chain h hs).2.2.2 i hi
  cases hx; cases hv
  exact ⟨w, hw, ho⟩

/-- **`colMap .first n a a` with the post chain `[(op, c)]` is `op` of the constant `c` and each word of `a`**: a map
with a constant operand is one `kscan` (`colMap_const_eq`); `colMap_first_chain` at `i64` and a one-step chain. -/
theorem colMap_post {op : Op} {n : USize} {a e : Enc} {c : UInt64}
    (h : colMap .first n a a .i64 .i64 [] [(op, c)] = .ok e) : (raw .i64 n e).size = n.toNat ∧
      ∀ i < n.toNat, op.eval c ((raw .i64 n a)[i]?.getD 0) = .ok ((raw .i64 n e)[i]?.getD 0) := by
  have hs : kscanStream .first [(n, a), (n, a)] [] [(op, c)] = false := by simp [kscanStream]
  refine ⟨(colMap_chain h hs).2.2.1, fun i hi => ?_⟩
  obtain ⟨w, hw, ho⟩ := colMap_first_chain h i hi hs
  simp only [ho, Option.getD_some, if_neg (by decide : QAtomicType.i64 ≠ .u1)]
  simpa [chain] using hw

/-- `x - b` as a post step:`(.add, 0 - b)`, since `kscan` has no step subtracting its constant from the word. -/
theorem neg_add_word (a b : UInt64) : 0 - b + a = a - b := by
  rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.zero_add, UInt64.add_comm]

/-- **An ordered element is its word read at its type**: element `i` of a column of an ordered atom `t` (`ordNum`: the
number atoms, `char`, `date`, `datetime`) is `ofBits t` of word `i` of `Enc.raw t`, at every encoding `Enc.WF` admits
(`Arr.get_i64` reads `i64`'s). -/
theorem Arr.get_word {t : QAtomicType} {n : USize} (x : Arr t n) (ht : t.ordNum.isSome) (i : Fin n.toNat) :
    x.get i = QAtomicType.ofBits t ((raw t n x.enc)[i.1]?.getD 0) := by
  have hw := x.wf
  obtain ⟨w, hwd⟩ : ∃ w, t.width = some w := by cases t <;> first | exact absurd ht (by decide) | exact ⟨_, rfl⟩
  have hg := QAtomicType.ne_general_of_width hwd
  have hu : t ≠ .u1 := by rintro rfl; exact absurd ht (by decide)
  have ofA : ∀ a, (Dep.Carrier.of? t (Column.atomOfBits t a hg)).getD default = QAtomicType.ofBits t a := by
    intro a; cases t <;> first | rfl | exact absurd ht (by decide)
  rw [Arr.get_ne x i hg, ← ofA]
  suffices e : Enc.get t n x.enc i.1 = some (Column.atomOfBits t ((raw t n x.enc)[i.1]?.getD 0) hg) by rw [e]; rfl
  cases t <;> first | exact absurd ht (by decide) | skip
  all_goals
    cases hc : x.enc <;> rw [hc] at hw <;> simp only [Enc.WF, QAtomicType.width] at hw <;>
      simp only [Enc.get, raw, QAtomicType.width, Array.getElem?_map, Array.getElem?_range, i.2,
        if_true, Option.map_some, Option.getD_some, foRBits_starts, Option.some.injEq] <;>
      first | rfl | exact (atomOfBits_mod rfl (by decide) _).symm | simp_all

/-- **`shiftCol n s` is the words `k + s`**. -/
theorem shiftCol_raw {n : USize} {s : UInt64} {o : Enc} (h : shiftCol n s = .ok o) :
    ∀ k < n.toNat, (raw .i64 n o)[k]?.getD 0 = k.toUInt64 + s := by
  intro k hk
  have hr := (colMap_post h).2 k hk
  have hp : (raw .i64 n (.pos : Enc))[k]?.getD 0 = k.toUInt64 := by
    simp only [raw, Array.getElem?_map, Array.getElem?_range, hk, if_true, Option.map_some, Option.getD_some]
  rw [hp] at hr
  simp only [Op.eval, Except.ok.injEq] at hr
  rw [← hr, UInt64.add_comm]

/-- **A source's word read at `t` is its `i64` word cut to `t`'s width** (a boolean's to its bit), in every well-formed
column: `raw_foR` at `t` and at `i64`, or `pos`, an `i64` column, read at `i64` both times. -/
theorem raw_cut {t : QAtomicType} {w : Nat} (ht : t.width = some w) {m : USize} {e : Enc} (hw : Enc.WF t m e)
    {k : Nat} (hk : k < m.toNat) :
    (raw t m e)[k]? = some (UInt64.ofNat (((raw .i64 m e)[k]?.getD 0).toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) := by
  cases e with
  | foR md pk =>
    have hr : (raw .i64 m (.foR md pk : Enc))[k]?.getD 0 = Column.foRBits md pk (Column.blockStarts md) k := by
      simp only [raw_foR .i64 8 rfl (by decide : QAtomicType.i64 ≠ .u1), Array.getElem?_map, Array.getElem?_range, hk,
        if_true, Option.map_some, Option.getD_some, Nat.reduceMul, ofNat_toNat_mod64]
    rw [hr]
    by_cases hb : t = .u1
    · subst hb; simp [Enc.raw, hk]
    · rw [raw_foR t w ht hb]; simp [hb, hk]
  | pos =>
    cases t <;> simp only [Enc.WF] at hw
    obtain rfl : w = 8 := (Option.some.inj (ht : some 8 = some w)).symm
    simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, hk, if_true, Option.map_some, Option.getD_some,
      Option.some.injEq]
    exact (mod_i64 _).symm

/-- A non-null row of an `Opt` avoids the forbidden word read at `t`: what a stream asks of that row (`kscan_stream_get`). The
fact inside `Opt.stream_noMin` (`Run/Cols.lean`), which exports it only for the whole stream. -/
theorem Opt.cut_ne_min {t : QAtomicType} {m : USize} (z : Opt t m) {k : Nat} (hk : k < m.toNat)
    (hf : (foRNuls m z.enc)[k]?.getD 0 = 0) : cutBit t ((raw t m z.enc)[k]?.getD 0) ≠ t.forbidden.toUInt64 := by
  intro hc
  have hs : k < (foRNuls m z.enc).size := by rw [foRNuls_size]; exact hk
  rw [Array.getElem?_eq_getElem hs, Option.getD_some] at hf
  unfold cutBit at hc
  split at hc
  · have hz := t.forbidden_ge
    have := congrArg UInt64.toNat hc
    simp at this; omega
  · exact z.noMin k hk (by rw [Array.getElem?_eq_getElem hs, hf]) (raw_minWord hc)

/-- A stream of two columns with no null has no flag: the writer then takes any word (`kscan_stream_get`'s right side). -/
theorem Arr.streamNul_plain {t : QAtomicType} {n₁ n₂ : USize} (x : Arr t n₁) (y : Arr t n₂) :
    (streamNul [(n₁, x.enc), (n₂, y.enc)]).any (· != 0) = false := by
  have all : ∀ {m : USize} (z : Arr t m), ∀ v ∈ foRNuls m z.enc, v = 0 := fun {m} z v hv => by
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hv
    have := foRNuls_plain z.wf z.plain (show i < m.toNat by rwa [foRNuls_size] at hi)
    rw [Array.getElem?_eq_getElem hi] at this
    exact Option.some.inj this
  rw [Array.any_eq_false']
  intro v hv
  simp only [streamNul, List.foldl_cons, List.foldl_nil, Array.empty_append, Array.mem_append] at hv
  rcases hv with h | h
  · rw [all x v h]; decide
  · rw [all y v h]; decide

/-- The writer's per-row premise (`foRNuls_wordsFoR`) at row `k` of source `j`, from that row's (`kscan_stream_get`'s). -/
theorem stream_writer_hm {t : QAtomicType} {n : USize} {es : List (USize × Enc)} (hwid : t.width.isSome)
    (hW : ∀ p ∈ es, Enc.WF t p.1 p.2) (hn : (es.map (·.1.toNat)).sum = n.toNat) {j k : Nat} (hj : j < es.length)
    (hk : k < es[j].1.toNat) {i : Nat} (hi : i = ((es.take j).map (·.1.toNat)).sum + k) (hlt : i < n.toNat)
    (hm : (foRNuls es[j].1 es[j].2)[k]?.getD 0 = 0 →
      cutBit t ((es[j].2.raw t es[j].1)[k]?.getD 0) ≠ t.forbidden.toUInt64 ∨ (streamNul es).any (· != 0) = false)
    (hi' : i < ((streamRaw t es).map (cutBit t)).size)
    (hb : Column.bitAt (if (streamNul es).any (· != 0) then nulMap (streamNul es) else .empty) i = false) :
    ((streamRaw t es).map (cutBit t))[i] ≠ t.forbidden.toUInt64 ∨ ∀ l < ((streamRaw t es).map (cutBit t)).size,
      Column.bitAt (if (streamNul es).any (· != 0) then nulMap (streamNul es) else .empty) l = false := by
  subst hi
  have hnn : ((es.take j).map (·.1.toNat)).sum + k < (streamNul es).size := by rw [streamNul_size, hn]; exact hlt
  have e1 : (streamNul es)[((es.take j).map (·.1.toNat)).sum + k]? = (foRNuls es[j].1 es[j].2)[k]? := by
    rw [streamNul_eq]; exact joined_get (fun p => foRNuls p.1 p.2) (fun p _ => foRNuls_size _ _) hj hk
  have e2 : (streamRaw t es)[((es.take j).map (·.1.toNat)).sum + k]? = (raw t es[j].1 es[j].2)[k]? := by
    unfold streamRaw
    exact joined_get (fun p => p.2.raw t p.1) (fun p hp => raw_size_wf hwid (hW p hp)) hj hk
  rw [bitAt_stream hnn, e1] at hb
  rcases hm (by simpa using hb) with h | h
  · left
    have hS : ((es.take j).map (·.1.toNat)).sum + k < (streamRaw t es).size := by simpa using hi'
    rw [Array.getElem?_eq_getElem hS] at e2
    rw [Array.getElem_map]
    rwa [← e2, Option.getD_some] at h
  · exact .inr fun l _ => by simp [h, bitAt_empty]

/-- **A stream's answer reads each source's rows, null included**, as `Opt.get_eq_of_raw` asks: row `S + k` of the answer
`z` (`streamEnc`), `S` the rows of the sources before source `j`, is row `k` of that source `src`. The flags are
`kscan_stream_get`'s (`foRNuls_wordsFoR`, `bitAt_stream`, `joined_get`), the words `raw_cut` and `atomOfBits_mod`
(`atom_of_cut` at a boolean). -/
theorem Opt.stream_get {t : QAtomicType} {n : USize} {es : List (USize × Enc)} (hwid : t.width.isSome)
    (hW : ∀ p ∈ es, Enc.WF t p.1 p.2) (hn : (es.map (·.1.toNat)).sum = n.toNat) {j k : Nat} (hj : j < es.length)
    (hk : k < es[j].1.toNat) (z : Opt t n) (hz : z.enc = streamEnc t t es) (src : Opt t es[j].1)
    (hs : src.enc = es[j].2) (i : Fin n.toNat) (hi : i.1 = ((es.take j).map (·.1.toNat)).sum + k)
    (hm : (foRNuls es[j].1 es[j].2)[k]?.getD 0 = 0 →
      cutBit t ((es[j].2.raw t es[j].1)[k]?.getD 0) ≠ t.forbidden.toUInt64 ∨ (streamNul es).any (· != 0) = false) :
    z.get i = src.get ⟨k, hk⟩ := by
  obtain ⟨w, ht⟩ := Option.isSome_iff_exists.1 hwid
  obtain ⟨i, hlt⟩ := i
  dsimp only at hi; subst hi
  have hsz : n.toNat = ((streamRaw t es).map (cutBit t)).size := by
    rw [Array.size_map, streamRaw_size hwid hW, hn]
  have hnn : ((es.take j).map (·.1.toNat)).sum + k < (streamNul es).size := by rw [streamNul_size, hn]; exact hlt
  have e1 : (streamNul es)[((es.take j).map (·.1.toNat)).sum + k]? = (foRNuls es[j].1 es[j].2)[k]? := by
    rw [streamNul_eq]; exact joined_get (fun p => foRNuls p.1 p.2) (fun p _ => foRNuls_size _ _) hj hk
  have hf : (foRNuls n z.enc)[((es.take j).map (·.1.toNat)).sum + k]? = (foRNuls es[j].1 src.enc)[k]? := by
    rw [hz, hs]; unfold streamEnc
    have hi' : ((es.take j).map (·.1.toNat)).sum + k < ((streamRaw t es).map (cutBit t)).size := by rw [← hsz]; exact hlt
    rw [foRNuls_wordsFoR t _ _ hsz _ hi' (stream_writer_hm hwid hW hn hj hk rfl hlt hm hi'), bitAt_stream hnn, e1]
    exact (foRNuls_bit _ _ hk).symm
  refine Opt.get_eq_of_raw z src ⟨_, hlt⟩ ⟨k, hk⟩ hf fun h0 hg a b ha hb hu => ?_
  have h0' : (foRNuls es[j].1 es[j].2)[k]? = some 0 := by rw [← hs, ← hf]; exact h0
  obtain ⟨md, pk, hE⟩ : ∃ md pk, z.enc = .foR md pk := ⟨_, _, by rw [hz]; rfl⟩
  have hg' := kscan_stream_get (s := t) (t := t) hwid hW hn hj hk (md := md) (pk := pk) (hz.symm.trans hE) hm
  simp only [h0', Option.getD_some, bne_self_eq_false, Bool.false_eq_true, if_false] at hg'
  rw [hs] at hb
  have hb' := raw_cut ht (hW _ (List.getElem_mem hj)) hk
  rw [hb, Option.getD_some] at hb'
  rw [hb', Option.getD_some] at hg'
  rw [hE, raw_foR .i64 8 rfl (by decide : QAtomicType.i64 ≠ .u1)] at ha
  simp only [Array.getElem?_map, Array.getElem?_range, hlt, if_true, Option.map_some, Nat.reduceMul,
    ofNat_toNat_mod64, Option.some.injEq] at ha
  unfold Column.foROpt at hg'
  split at hg'; · cases hg'
  have hae : a = cutBit t (UInt64.ofNat (b.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) := by
    rw [← ha]; exact Option.some.inj hg'
  by_cases tu : t = .u1
  · subst tu
    have hb3 : b.toNat < 2 := by simpa using UInt64.lt_iff_toNat_lt.1 (hu rfl).2
    have : a = b := by
      rw [hae]; simp only [cutBit, if_true]
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_mod, UInt64.toNat_ofNat]; omega
    rw [this]
  · rw [hae]; simp only [cutBit, tu, if_false]; exact atomOfBits_mod ht tu b

/-- **A stream's answer reads each source's raw word and flag**: at row `S + k` (`S` the rows before source `j`) the flag
is the source's, and where it is `0` the `i64` word is the source's word read at `t`, cut to `t`'s reading (`cutBit`).
At a flagged row the word is the block's top residual (`raw_wordsFoR_of_bit`), so no word is claimed there. -/
theorem Opt.stream_raw {t : QAtomicType} {n : USize} {es : List (USize × Enc)} (hwid : t.width.isSome)
    (hW : ∀ p ∈ es, Enc.WF t p.1 p.2) (hn : (es.map (·.1.toNat)).sum = n.toNat) {j k : Nat} (hj : j < es.length)
    (hk : k < es[j].1.toNat) {i : Nat} (hi : i = ((es.take j).map (·.1.toNat)).sum + k) (hlt : i < n.toNat)
    (hm : (foRNuls es[j].1 es[j].2)[k]?.getD 0 = 0 →
      cutBit t ((es[j].2.raw t es[j].1)[k]?.getD 0) ≠ t.forbidden.toUInt64 ∨ (streamNul es).any (· != 0) = false) :
    (foRNuls n (streamEnc t t es))[i]? = (foRNuls es[j].1 es[j].2)[k]? ∧ ((foRNuls es[j].1 es[j].2)[k]? = some 0 →
      (raw .i64 n (streamEnc t t es))[i]? = some (cutBit t ((raw t es[j].1 es[j].2)[k]?.getD 0))) := by
  subst hi
  have hws : n.toNat = ((streamRaw t es).map (cutBit t)).size := by
    rw [Array.size_map, streamRaw_size hwid hW, hn]
  have hlt' : ((es.take j).map (·.1.toNat)).sum + k < ((streamRaw t es).map (cutBit t)).size := by rw [← hws]; exact hlt
  have hnn : ((es.take j).map (·.1.toNat)).sum + k < (streamNul es).size := by rw [streamNul_size, hn]; exact hlt
  have e1 : (streamNul es)[((es.take j).map (·.1.toNat)).sum + k]? = (foRNuls es[j].1 es[j].2)[k]? := by
    rw [streamNul_eq]; exact joined_get (fun p => foRNuls p.1 p.2) (fun p _ => foRNuls_size _ _) hj hk
  have hf : (foRNuls n (streamEnc t t es))[((es.take j).map (·.1.toNat)).sum + k]? =
      (foRNuls es[j].1 es[j].2)[k]? := by
    unfold streamEnc
    rw [foRNuls_wordsFoR t _ _ hws _ hlt' (stream_writer_hm hwid hW hn hj hk rfl hlt hm hlt'), bitAt_stream hnn, e1]
    exact (foRNuls_bit _ _ hk).symm
  refine ⟨hf, fun h0 => ?_⟩
  have e2 : (streamRaw t es)[((es.take j).map (·.1.toNat)).sum + k]? = (raw t es[j].1 es[j].2)[k]? := by
    unfold streamRaw
    exact joined_get (fun p => p.2.raw t p.1) (fun p hp => raw_size_wf hwid (hW p hp)) hj hk
  have hS : ((es.take j).map (·.1.toNat)).sum + k < (streamRaw t es).size := by
    rw [streamRaw_size hwid hW, hn]; exact hlt
  rw [Array.getElem?_eq_getElem hS] at e2
  unfold streamEnc
  have hb : Column.bitAt (if (streamNul es).any (· != 0) then nulMap (streamNul es) else .empty)
      (((es.take j).map (·.1.toNat)).sum + k) = false := by rw [bitAt_stream hnn, e1, h0]; rfl
  rw [raw_wordsFoR_of_bit t _ _ (m := n) hws.symm _ hlt' hb (stream_writer_hm hwid hW hn hj hk rfl hlt hm hlt' hb), ← e2,
    Option.getD_some, Array.getElem_map]

/-- **What a successful `Opt.concat` is**: its answer is the stream `streamEnc` of the two sources, a column every kernel
reads, and the sources sum to `n` rows at a type with a width. -/
theorem Opt.concat_enc {t : QAtomicType} {n₁ n₂ n : USize} {x : Opt t n₁} {y : Opt t n₂} {z : Opt t n}
    (h : Opt.concat n x y = .ok z) : z.enc = streamEnc t t [(n₁, x.enc), (n₂, y.enc)] ∧ Kernel.Enc.Valid n z.enc ∧
      n₁.toNat + n₂.toNat = n.toNat ∧ t.width.isSome := by
  unfold Opt.concat at h
  split at h
  · rename_i hn
    split at h
    · rename_i w hw
      split at h
      · rename_i r hr
        cases h
        obtain ⟨h1, h2, -⟩ := kscan_stream_closed (s := t) hw (by rw [hw]; rfl) (n := n)
          (es := [(n₁, x.enc), (n₂, y.enc)]) (by simp; exact ⟨x.wf, y.wf⟩) (by simp) (by simpa using hn)
        rw [hr] at h1
        have e : r.1 = streamEnc t t [(n₁, x.enc), (n₂, y.enc)] := congrArg Prod.fst (Except.ok.inj h1)
        exact ⟨e, by show Kernel.Enc.Valid n r.1; rw [e]; exact h2, hn, by rw [hw]; rfl⟩
      · cases h
    · cases h
  · cases h

/-- **Element `c` of `Opt.concat`** is element `c` of `x` below `n₁`, element `c - n₁` of `y` from there, a null
included: the one `kscan` stream reads each source's rows back (`Opt.stream_get`). -/
theorem Opt.concat_get {t : QAtomicType} {n₁ n₂ n : USize} {x : Opt t n₁} {y : Opt t n₂} {z : Opt t n}
    (hn : n.toNat = n₁.toNat + n₂.toNat) (h : Opt.concat n x y = .ok z) (c : Fin n.toNat) :
    z.get c = if hc : c.1 < n₁.toNat then x.get ⟨c.1, hc⟩ else y.get ⟨c.1 - n₁.toNat, by omega⟩ := by
  obtain ⟨hz, -, -, hwid⟩ := Opt.concat_enc h
  have hW : ∀ p ∈ [(n₁, x.enc), (n₂, y.enc)], Enc.WF t p.1 p.2 := by simp; exact ⟨x.wf, y.wf⟩
  have hs : (([(n₁, x.enc), (n₂, y.enc)] : List (USize × Enc)).map (·.1.toNat)).sum = n.toNat := by simp; omega
  split
  · rename_i hc
    exact Opt.stream_get hwid hW hs (j := 0) (k := c.1) (by simp) (by simpa using hc) z hz x rfl c (by simp)
      fun hf => .inl (x.cut_ne_min hc hf)
  · rename_i hc
    exact Opt.stream_get hwid hW hs (j := 1) (k := c.1 - n₁.toNat) (by simp) (by simp; omega) z hz y rfl c
      (by simp; omega) fun hf => .inl (y.cut_ne_min (by omega) hf)

/-- **The raw flag and word at row `c` of a two-source stream**: `Opt.stream_raw` at source `0` below `n₁`, `1` from there. -/
theorem concat_stream_raw {t : QAtomicType} {n₁ n₂ n : USize} {a b : Enc} (hwid : t.width.isSome)
    (hWa : Enc.WF t n₁ a) (hWb : Enc.WF t n₂ b) (hn : n.toNat = n₁.toNat + n₂.toNat)
    (hm : ∀ (j k : Nat) (hj : j < 2), k < ([(n₁, a), (n₂, b)][j]'hj).1.toNat →
      (foRNuls ([(n₁, a), (n₂, b)][j]'hj).1 ([(n₁, a), (n₂, b)][j]'hj).2)[k]?.getD 0 = 0 →
        cutBit t ((([(n₁, a), (n₂, b)][j]'hj).2.raw t ([(n₁, a), (n₂, b)][j]'hj).1)[k]?.getD 0) ≠ t.forbidden.toUInt64 ∨
          (streamNul [(n₁, a), (n₂, b)]).any (· != 0) = false) (c : Fin n.toNat) :
    (foRNuls n (streamEnc t t [(n₁, a), (n₂, b)]))[c.1]? = (if hc : c.1 < n₁.toNat then (foRNuls n₁ a)[c.1]?
        else (foRNuls n₂ b)[c.1 - n₁.toNat]?) ∧
      ((foRNuls n (streamEnc t t [(n₁, a), (n₂, b)]))[c.1]? = some 0 →
        (raw .i64 n (streamEnc t t [(n₁, a), (n₂, b)]))[c.1]? = some (cutBit t ((if hc : c.1 < n₁.toNat then
          (raw t n₁ a)[c.1]? else (raw t n₂ b)[c.1 - n₁.toNat]?).getD 0))) := by
  have hW : ∀ p ∈ [(n₁, a), (n₂, b)], Enc.WF t p.1 p.2 := by simp; exact ⟨hWa, hWb⟩
  have hs : (([(n₁, a), (n₂, b)] : List (USize × Enc)).map (·.1.toNat)).sum = n.toNat := by simp; omega
  by_cases hc : c.1 < n₁.toNat
  · simp only [dif_pos hc]
    obtain ⟨h1, h2⟩ := Opt.stream_raw (es := [(n₁, a), (n₂, b)]) hwid hW hs (j := 0) (k := c.1) (by simp)
      (by simpa using hc) (i := c.1) (by simp) c.2 (hm 0 c.1 (by omega) hc)
    exact ⟨h1, fun h0 => h2 (h1.symm.trans h0)⟩
  · simp only [dif_neg hc]
    have hk : c.1 - n₁.toNat < n₂.toNat := by omega
    obtain ⟨h1, h2⟩ := Opt.stream_raw (es := [(n₁, a), (n₂, b)]) hwid hW hs (j := 1) (k := c.1 - n₁.toNat)
      (by simp) (by simpa using hk) (i := c.1) (by simp; omega) c.2 (hm 1 _ (by omega) hk)
    exact ⟨h1, fun h0 => h2 (h1.symm.trans h0)⟩

/-- **The raw flag and word at row `c` of `Opt.concat`**: the flag of `x` below `n₁`, of `y` at `c - n₁` from there
(`Opt.stream_raw`); where it is `0`, the `i64` word is that source's word read at `t`, cut by `cutBit t`. -/
theorem Opt.concat_raw {t : QAtomicType} {n₁ n₂ n : USize} {x : Opt t n₁} {y : Opt t n₂} {z : Opt t n}
    (hn : n.toNat = n₁.toNat + n₂.toNat) (h : Opt.concat n x y = .ok z) (c : Fin n.toNat) :
    (foRNuls n z.enc)[c.1]? = (if hc : c.1 < n₁.toNat then (foRNuls n₁ x.enc)[c.1]?
        else (foRNuls n₂ y.enc)[c.1 - n₁.toNat]?) ∧
      ((foRNuls n z.enc)[c.1]? = some 0 → (raw .i64 n z.enc)[c.1]? = some (cutBit t ((if hc : c.1 < n₁.toNat then
        (raw t n₁ x.enc)[c.1]? else (raw t n₂ y.enc)[c.1 - n₁.toNat]?).getD 0))) := by
  obtain ⟨hz, -, -, hwid⟩ := Opt.concat_enc h
  rw [hz]
  refine concat_stream_raw hwid x.wf y.wf hn (fun j k hj hk hf => .inl ?_) c
  match j, hj with
  | 0, _ => exact x.cut_ne_min hk hf
  | 1, _ => exact y.cut_ne_min hk hf

/-- **What a successful `Arr.concat` is**: `Opt.concat_enc` for its own `kscan`. -/
theorem Arr.concat_enc {t : QAtomicType} {n₁ n₂ n : USize} {x : Arr t n₁} {y : Arr t n₂} {z : Arr t n}
    (h : Arr.concat n x y = .ok z) : z.enc = streamEnc t t [(n₁, x.enc), (n₂, y.enc)] ∧ t.width.isSome := by
  unfold Arr.concat at h
  split at h
  · rename_i hn
    split at h
    · rename_i w hw
      split at h
      · rename_i r hr
        cases h
        obtain ⟨h1, -, -⟩ := kscan_stream_closed (s := t) hw (by rw [hw]; rfl) (n := n)
          (es := [(n₁, x.enc), (n₂, y.enc)]) (by simp; exact ⟨x.wf, y.wf⟩) (by simp) (by simpa using hn)
        rw [hr] at h1
        exact ⟨congrArg Prod.fst (Except.ok.inj h1), by rw [hw]; rfl⟩
      · cases h
    · cases h
  · cases h

/-- Two columns' elements agree where `z`'s word at row `i` is `src`'s word at row `k`, cut to `t`'s reading. -/
theorem Arr.get_of_cut {t : QAtomicType} {w : Nat} (ht : t.width = some w) {n m : USize} (z : Arr t n) (src : Arr t m)
    (i : Fin n.toNat) (k : Fin m.toNat)
    (h : (raw .i64 n z.enc)[i.1]? = some (cutBit t ((raw t m src.enc)[k.1]?.getD 0))) : z.get i = src.get k := by
  have hg : t ≠ .general := by rintro rfl; simp [QAtomicType.width] at ht
  obtain ⟨a, ha, -, ex⟩ := Arr.get_raw_atom z hg i
  obtain ⟨b, hb, hub, ey⟩ := Arr.get_raw_atom src hg k
  have hae : a = cutBit t (UInt64.ofNat (b.toNat % 2 ^ (if t = .u1 then 1 else 8 * w))) := by
    rw [raw_cut ht src.wf k.2, hb] at h
    exact Option.some.inj (ha.symm.trans h)
  rw [ex, ey]
  by_cases tu : t = .u1
  · subst tu
    have hb3 : b.toNat < 2 := by simpa using UInt64.lt_iff_toNat_lt.1 (hub rfl)
    have : a = b := by
      rw [hae]; simp only [cutBit, if_true]
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_mod, UInt64.toNat_ofNat]; omega
    subst this; rfl
  · subst hae; simp only [cutBit, tu, if_false, atomOfBits_mod ht tu b]

/-- **Element `c` of `Arr.concat`**: its stream's raw words (`concat_stream_raw`), none flagged. -/
theorem Arr.concat_get {t : QAtomicType} {n₁ n₂ n : USize} {x : Arr t n₁} {y : Arr t n₂} {z : Arr t n}
    (hn : n.toNat = n₁.toNat + n₂.toNat) (h : Arr.concat n x y = .ok z) (c : Fin n.toNat) :
    z.get c = if hc : c.1 < n₁.toNat then x.get ⟨c.1, hc⟩ else y.get ⟨c.1 - n₁.toNat, by omega⟩ := by
  obtain ⟨hz, hwid⟩ := Arr.concat_enc h
  obtain ⟨w, ht⟩ := Option.isSome_iff_exists.1 hwid
  obtain ⟨f, hw⟩ := concat_stream_raw hwid x.wf y.wf hn (fun _ _ _ _ _ => .inr (Arr.streamNul_plain x y)) c
  split
  · rename_i hc
    simp only [dif_pos hc] at f hw
    exact Arr.get_of_cut ht z x c ⟨c.1, hc⟩ (by rw [hz]; exact hw (f.trans (foRNuls_plain x.wf x.plain hc)))
  · rename_i hc
    have hk : c.1 - n₁.toNat < n₂.toNat := by omega
    simp only [dif_neg hc] at f hw
    exact Arr.get_of_cut ht z y c ⟨_, hk⟩ (by rw [hz]; exact hw (f.trans (foRNuls_plain y.wf y.plain hk)))

/-- What `catRows` answers: the summed count. -/
theorem catRows_ok {n₁ n₂ n : USize} (h : catRows n₁ n₂ = .ok n) : n.toNat = n₁.toNat + n₂.toNat := by
  unfold catRows at h
  split at h
  · rename_i hlt
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact USize.toNat_ofNat_of_lt' hlt
  · cases h

/-- **`Arr.clampShift c s x`** reads each long of `x` clamped into `[0, c]`, plus `s`, where `c + s` is below `2^63`. -/
theorem Arr.clampShift_get {n : USize} {c s : UInt64} {x y : Arr .i64 n} (hcs : c.toNat + s.toNat < 2 ^ 63)
    (h : x.clampShift c s = .ok y) (i : Fin n.toNat) :
    (y.get i).toInt = min (max (x.get i).toInt 0) c.toNat + s.toNat := by
  unfold Arr.clampShift colArr at h
  split at h
  · rename_i o ho
    cases h
    obtain ⟨-, -, -, hr⟩ := colMap_chain ho
    obtain ⟨x', y', v, W, hx, hy, hv, hw, ho'⟩ := hr i.1 i.2
    cases hx; cases hy; cases hv
    rw [Arr.get_i64, Arr.get_i64]
    show ((raw .i64 n o)[i.1]?.getD 0).toInt64.toInt = _
    rw [ho', Option.getD_some, if_neg (by decide : QAtomicType.i64 ≠ .u1)]
    generalize (raw .i64 n x.enc)[i.1]?.getD 0 = w at hw ⊢
    have e : s + (if (if (0 : UInt64).toInt64 < w.toInt64 then w else 0).toInt64 < c.toInt64 then
        (if (0 : UInt64).toInt64 < w.toInt64 then w else 0) else c) = W := Except.ok.inj hw
    subst e
    have hc : c.toInt64.toInt = c.toNat := by rw [Verify.toInt_toInt64, if_pos (by omega)]
    have h0 : (0 : UInt64).toInt64.toInt = 0 := rfl
    have hz0 : (0 : UInt64).toNat = 0 := rfl
    have hW := Verify.toInt_toInt64 w
    have hw := UInt64.toNat_lt w
    -- each branch adds `s` to a word `X ≤ c`, which stays below `2^63`
    have key : ∀ X : UInt64, X.toNat ≤ c.toNat → (s + X).toInt64.toInt = X.toNat + s.toNat := fun X hX => by
      rw [Verify.toInt_toInt64, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]; omega
    simp only [Int64.lt_iff_toInt_lt, hc, h0]
    by_cases h1 : 0 < w.toInt64.toInt
    · simp only [h1, ↓reduceIte]
      by_cases h2 : w.toInt64.toInt < (c.toNat : Int)
      · simp only [h2, ↓reduceIte]; rw [key w (by split at hW <;> omega)]; split at hW <;> omega
      · simp only [h2, ↓reduceIte]; rw [key c (Nat.le_refl _)]; split at hW <;> omega
    · simp only [h1, ↓reduceIte, h0]
      by_cases h2 : (0 : Int) < c.toNat
      · simp only [h2, ↓reduceIte]; rw [key 0 (by rw [hz0]; omega)]; split at hW <;> omega
      · simp only [h2, ↓reduceIte]; rw [key c (Nat.le_refl _)]; split at hW <;> omega
  · cases h

/-- A word `w` below `2^63 - s` as a long, shifted by `s`: the addition does not wrap. -/
theorem Int64.toInt_add_shift (w s : UInt64) (h0 : 0 ≤ w.toInt64.toInt) (hs : w.toInt64.toInt + s.toNat < 2 ^ 63) :
    (w + s).toInt64.toInt = w.toInt64.toInt + s.toNat := by
  have hw := UInt64.toNat_lt w
  have hsl := UInt64.toNat_lt s
  have hW := Verify.toInt_toInt64 w
  split at hW
  · rw [hW] at h0 hs ⊢
    rw [Verify.toInt_toInt64, UInt64.toNat_add, if_pos (by omega)]; omega
  · omega

/-- **`Arr.shift s x`** reads each long of `x` plus `s`, where that long is in `[0, 2^63 - s)`. -/
theorem Arr.shift_get {n : USize} {s : UInt64} {x y : Arr .i64 n} (h : x.shift s = .ok y) (i : Fin n.toNat)
    (h0 : 0 ≤ (x.get i).toInt) (hs : (x.get i).toInt + s.toNat < 2 ^ 63) :
    (y.get i).toInt = (x.get i).toInt + s.toNat := by
  unfold Arr.shift colArr at h
  split at h
  · rename_i o ho
    cases h
    have r3 := (colMap_post ho).2 i.1 i.2
    simp only [Op.eval] at r3; rw [UInt64.add_comm] at r3
    rw [Arr.get_i64] at h0 hs
    rw [Arr.get_i64, Arr.get_i64]
    show ((raw .i64 n o)[i.1]?.getD 0).toInt64.toInt = _
    generalize (raw .i64 n x.enc)[i.1]?.getD 0 = w at r3 h0 hs ⊢
    generalize (raw .i64 n o)[i.1]?.getD 0 = O at r3 ⊢
    have e3 : w + s = O := Except.ok.inj r3
    subst e3
    exact Int64.toInt_add_shift w s h0 hs
  · cases h

/-- **The checked `kscan` of `max n a a` with the post step `add s` flags and shifts as `Opt.shift` says**: row `i` of the
answer has `a`'s own flag (`foRNuls`: `kscan_nul_row` flags `and` of the sources' flags, `a` twice) and, off a null, the word
`s + a[i]` (`max` of a word with itself is the word, `fill` read at a null being no word of the answer). -/
theorem colMap_max_self {n : USize} {a o : Enc} {s : UInt64} {c : Option UInt64} (hW : Enc.WF .i64 n a)
    (h : kscan .max false .i64 .i64 n none [(n, a), (n, a)] [] [(.add, s)] false true = .ok (o, c)) : ∀ i < n.toNat,
      (foRNuls n o)[i]? = (foRNuls n a)[i]? ∧
        ((foRNuls n a)[i]? = some 0 → (raw .i64 n o)[i]? = some (s + (raw .i64 n a)[i]?.getD 0)) := by
  have hs : kscanStream .max [(n, a), (n, a)] [] [(.add, s)] = false := by simp [kscanStream]
  have hWs : ∀ p ∈ [(n, a), (n, a)], Enc.WF .i64 p.1 p.2 := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> exact hW
  by_cases hN : hasNul a = true
  · obtain ⟨out, nl, hos, hnl, hr1, hV, hF, p, ps, hes, hrow⟩ := kscan_nul_row (b := .and)
      (fill := 0x8000000000000000) rfl (by decide : (QAtomicType.i64).width = some 8) (by decide) hs hWs ⟨(n, a), by simp, hN⟩ h
    simp only [List.cons.injEq] at hes; obtain ⟨rfl, rfl, -⟩ := hes
    dsimp only at hr1
    intro i hi
    obtain ⟨hv, hn1, hn2, hne⟩ := hrow i hi
    replace hne := hne rfl
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, Op.eval, bind, Except.bind, pure,
      Except.pure, UInt64.and_self, Except.ok.injEq] at hn1
    have hf := foRNuls_bit n a hi
    have hword : rdNul n a i = 0 → (foRNuls n a)[i]? = some 0 ∧ out[i]?.getD 0 = s + (raw .i64 n a)[i]?.getD 0 := by
      intro hr0
      have h0 : (foRNuls n a)[i]? = some 0 := by
        have h' := hr0
        simp [rdNul] at h'
        rw [hf]; simp [h']
      refine ⟨h0, ?_⟩
      simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, Op.eval, bind, Except.bind, pure,
        Except.pure, rdFill, hr0, bne_self_eq_false, Bool.false_eq_true, if_false, chain, ite_self, Except.ok.injEq,
        Array.getElem?_eq_getElem (show i < out.size by omega), Option.getD_some] at hv
      rw [Array.getElem?_eq_getElem (show i < out.size by omega), Option.getD_some, ← hv]
    have e1 : (foRNuls n o)[i]? = (foRNuls n a)[i]? := by
      rw [hn2 fun h0 => .inl (hne h0), hf]; show (some (if nl[i]?.getD 0 != 0 then 1 else 0) : Option UInt64) = _
      rw [← hn1]; rfl
    refine ⟨e1, fun h0 => ?_⟩
    have hr0 : rdNul n a i = 0 := by simp only [rdNul, h0]; rfl
    have hnl0 : nl[i]?.getD 0 = 0 := hn1.symm.trans hr0
    have hb : Column.bitAt (nulMap nl) i = false := by
      rw [nulMap, bitAt_packOf _ _ _ (show i < nl.size by omega), hnl0]; rfl
    have hi' : i < (out.map (cutBit .i64)).size := by simpa [hos] using hi
    have h2 := raw_wordsFoR_of_bit .i64 (out.map (cutBit .i64)) (nulMap nl) (m := n) (by simp [hos]) i hi' hb
      (.inl (by
        have := hne hnl0
        rw [Array.getElem?_eq_getElem (show i < out.size by omega), Option.getD_some] at this
        rwa [Array.getElem_map]))
    rw [← hr1] at h2
    rw [h2, ← (hword hr0).2]
    simp only [Array.getElem_map, cutBit, if_neg (by decide : QAtomicType.i64 ≠ .u1),
      Array.getElem?_eq_getElem (show i < out.size by omega), Option.getD_some]
  · have hN' : hasNul a = false := by simpa using hN
    have hF : (Op.max).nulFold = none ∨ ∀ p ∈ [(n, a), (n, a)], hasNul p.2 = false := Or.inr fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> exact hN'
    have ho : colMap .max n a a .i64 .i64 [] [(.add, s)] = .ok o := by
      simp [colMap, (kscan_noMin h).1, bind, Except.bind, pure, Except.pure]
    have hC := colMap_closed hs ho hF
    have hP := hC.2.2
    obtain ⟨-, -, -, hrow⟩ := colMap_chain ho hs (by decide) hF
    intro i hi
    refine ⟨by rw [foRNuls_plain hC.2.1 hP hi, foRNuls_plain hW hN' hi], fun _ => ?_⟩
    obtain ⟨x', y', v, w, hx, hy, hv, hw, ho⟩ := hrow i hi
    simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hx hy
    subst hx hy
    simp only [Op.eval, ite_self, Except.ok.injEq] at hv
    simp only [chain, List.foldlM_cons, List.foldlM_nil, Op.eval, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hw
    subst hv hw
    rw [ho, if_neg (by decide : QAtomicType.i64 ≠ .u1)]

/-- **`Opt.shift s x` reads each long of `x` plus `s`, a null staying null**: where every owned long is in
`[0, 2^63 - s)` (so no word wraps), `y.get i` is `none` at a null of `x` and `x`'s long plus `s` else. -/
theorem Opt.shift_get {n : USize} {s : UInt64} {x y : Opt .i64 n} (h : Opt.shift s x = .ok y) (i : Fin n.toNat)
    (hv : ∀ v, x.get i = some v → 0 ≤ v.toInt ∧ v.toInt + s.toNat < 2 ^ 63) :
    (y.get i).map Int64.toInt = (x.get i).map fun v => v.toInt + (s.toNat : Int) := by
  obtain ⟨c, hk⟩ := scanOpt_ok h
  obtain ⟨hf, hw⟩ := colMap_max_self x.wf hk i.1 i.2
  have hn : y.isNul i = x.isNul i := by
    have := (Opt.isNul_eq_false y i).trans ((by rw [hf] : _ ↔ _).trans (Opt.isNul_eq_false x i).symm)
    cases hx : x.isNul i <;> cases hy' : y.isNul i <;> simp_all
  cases hx : x.isNul i
  · have e1 := Opt.get_i64 x i hx
    have e2 := Opt.get_i64 y i (hn.trans hx)
    have hr := hw ((Opt.isNul_eq_false x i).1 hx)
    rw [e1] at hv ⊢; rw [e2, hr]
    obtain ⟨h0, hs⟩ := hv _ rfl
    simp only [Option.getD_some, Option.map_some, Option.some.injEq]
    rw [UInt64.add_comm s]; exact Int64.toInt_add_shift _ s h0 hs
  · rw [Opt.get_ne y i (by decide), Opt.get_ne x i (by decide), hn, hx]; rfl

/-- **The raw flag and word of `Opt.shift s x`**: row `i` has `x`'s flag, and at flag `0` the word `s + x`'s word
(`colMap_max_self`; at `t = .i64`, `cutBit` is the identity, so no cut is stated). -/
theorem Opt.shift_raw {n : USize} {s : UInt64} {x y : Opt .i64 n} (h : Opt.shift s x = .ok y) (i : Fin n.toNat) :
    (foRNuls n y.enc)[i.1]? = (foRNuls n x.enc)[i.1]? ∧
      ((foRNuls n x.enc)[i.1]? = some 0 → (raw .i64 n y.enc)[i.1]? = some (s + (raw .i64 n x.enc)[i.1]?.getD 0)) := by
  obtain ⟨c, hk⟩ := scanOpt_ok h
  exact colMap_max_self x.wf hk i.1 i.2

/-- **The raw flag and word of `ColB.shift s x`** at either ownership: `x`'s flag at row `i` (an `Arr` has none, `0`
throughout, `foRNuls_plain`), and at flag `0` the word `s + x`'s word (`Opt.shift_raw`, or `colMap_post` for `Arr.shift`). -/
theorem ColB.shift_raw {o : Bool} {n : USize} {s : UInt64} {x y : ColB o .i64 n} (h : ColB.shift s x = .ok y)
    (i : Fin n.toNat) :
    (foRNuls n (ColB.enc y))[i.1]? = (foRNuls n (ColB.enc x))[i.1]? ∧
      ((foRNuls n (ColB.enc x))[i.1]? = some 0 →
        (raw .i64 n (ColB.enc y))[i.1]? = some (s + (raw .i64 n (ColB.enc x))[i.1]?.getD 0)) := by
  cases o
  · replace h : Arr.shift s x = .ok y := h
    unfold Arr.shift colArr at h
    split at h
    · rename_i o ho
      cases h
      refine ⟨by simp only [ColB.enc]; rw [foRNuls_plain (Arr.wf _) (Arr.plain _) i.2,
        foRNuls_plain (Arr.wf x) (Arr.plain x) i.2], fun _ => ?_⟩
      obtain ⟨hsz, hr⟩ := colMap_post ho
      have r3 := hr i.1 i.2
      simp only [Op.eval] at r3
      have hlt : i.1 < (raw .i64 n o).size := by omega
      show (raw .i64 n o)[i.1]? = some (s + (raw .i64 n (Arr.enc x))[i.1]?.getD 0)
      rw [Array.getElem?_eq_getElem hlt]
      rw [Array.getElem?_eq_getElem hlt, Option.getD_some] at r3
      rw [Except.ok.inj r3]
    · cases h
  · exact Opt.shift_raw h i

/-- **Element `c` of `ColB.concat`** at either ownership:`Arr.concat_get`, or `Opt.concat_get` read through `getD`. -/
theorem ColB.concat_get {o : Bool} {t : QAtomicType} {n₁ n₂ n : USize} {x : ColB o t n₁} {y : ColB o t n₂} {z : ColB o t n}
    (hn : n.toNat = n₁.toNat + n₂.toNat) (h : ColB.concat n x y = .ok z) (c : Fin n.toNat) :
    ColB.get z c = if hc : c.1 < n₁.toNat then ColB.get x ⟨c.1, hc⟩ else ColB.get y ⟨c.1 - n₁.toNat, by omega⟩ := by
  cases o
  · exact Arr.concat_get hn h c
  · simp only [ColB.get, Opt.concat_get hn h c]; split <;> rfl

/-- **The raw flag and word at row `c` of `ColB.concat`** at either ownership: `Opt.concat_raw` (an `Arr` is an `Opt`
with no flag, `Opt.ofArr`). The flag and, where it is `0`, the `i64` word (cut by `cutBit t`) are those of `x` below
`n₁` and of `y` at `c - n₁` from there. -/
theorem ColB.concat_raw {o : Bool} {t : QAtomicType} {n₁ n₂ n : USize} {x : ColB o t n₁} {y : ColB o t n₂}
    {z : ColB o t n} (hn : n.toNat = n₁.toNat + n₂.toNat) (h : ColB.concat n x y = .ok z) (c : Fin n.toNat) :
    (foRNuls n (ColB.enc z))[c.1]? = (if hc : c.1 < n₁.toNat then (foRNuls n₁ (ColB.enc x))[c.1]?
        else (foRNuls n₂ (ColB.enc y))[c.1 - n₁.toNat]?) ∧
      ((foRNuls n (ColB.enc z))[c.1]? = some 0 → (raw .i64 n (ColB.enc z))[c.1]? =
        some (cutBit t ((if hc : c.1 < n₁.toNat then (raw t n₁ (ColB.enc x))[c.1]?
          else (raw t n₂ (ColB.enc y))[c.1 - n₁.toNat]?).getD 0))) := by
  cases o
  · change Arr.concat n x y = .ok z at h
    obtain ⟨hz, hwid⟩ := Arr.concat_enc h
    have := concat_stream_raw hwid x.wf y.wf hn (fun _ _ _ _ _ => .inr (Arr.streamNul_plain x y)) c
    rw [← hz] at this
    exact this
  · exact Opt.concat_raw hn h c

/-- **`ColB.shift s x` reads each long of `x` plus `s`** at a row of `P`, the rows `x` owns (`ColB.OwnedOn`: a null `Opt`
row reads `default`, no long), where that long is in `[0, 2^63 - s)`: `Arr.shift_get`, or `Opt.shift_get` through `getD`. -/
theorem ColB.shift_get {o : Bool} {n : USize} {s : UInt64} {x y : ColB o .i64 n} {P : Fin n.toNat → Prop}
    (h : ColB.shift s x = .ok y) (hx : ColB.OwnedOn x P) (i : Fin n.toNat) (hp : P i) (h0 : 0 ≤ (ColB.get x i).toInt)
    (hs : (ColB.get x i).toInt + s.toNat < 2 ^ 63) : (ColB.get y i).toInt = (ColB.get x i).toInt + s.toNat := by
  cases o
  · exact Arr.shift_get h i h0 hs
  · have hx' : ∀ i, (P i → Opt.get x i ≠ none) ∧ (¬P i → Opt.get x i = Opt.filler .i64) := hx
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((hx' i).1 hp)
    have := Opt.shift_get h i (fun v' hv' => by
      rw [hv] at hv'; cases hv'; simp only [ColB.get, hv, Option.getD_some] at h0 hs; exact ⟨h0, hs⟩)
    rw [hv] at this; simp only [Option.map_some] at this
    obtain ⟨w, hw⟩ := Option.map_eq_some_iff.1 this
    simp only [ColB.get, hv, hw.1, Option.getD_some] at h0 hs ⊢
    exact hw.2

/-- **`ColB.shift` keeps the owned rows**: `Opt.shift_get` maps a null to a null and a long to a long at every row,
the bound holding on `P` and a row off `P` being null. -/
theorem ColB.shift_owned {o : Bool} {n : USize} {s : UInt64} {x y : ColB o .i64 n} {P : Fin n.toNat → Prop}
    (h : ColB.shift s x = .ok y) (hx : ColB.OwnedOn x P)
    (hb : ∀ i, P i → 0 ≤ (ColB.get x i).toInt ∧ (ColB.get x i).toInt + s.toNat < 2 ^ 63) : ColB.OwnedOn y P := by
  cases o
  · trivial
  · have hx' : ∀ i, (P i → Opt.get x i ≠ none) ∧ (¬P i → Opt.get x i = none) := hx
    intro i
    have e := Opt.shift_get h i fun v hv => by
      have hp : P i := Classical.byContradiction fun hp => by rw [(hx' i).2 hp] at hv; cases hv
      have := hb i hp; simp only [ColB.get, hv, Option.getD_some] at this; exact this
    have hyx : Opt.get y i = none ↔ Opt.get x i = none := by
      cases hy : Opt.get y i <;> cases hz : Opt.get x i <;> rw [hy, hz] at e <;> simp at e ⊢
    exact ⟨fun hp hn => (hx' i).1 hp (hyx.1 hn), fun hp => hyx.2 ((hx' i).2 hp)⟩

/-- **`ColB.concat` owns the rows each side owns**, at their positions in the joined column (`Opt.concat_get`). -/
theorem ColB.concat_wf {o : Bool} {t : QAtomicType} {n₁ n₂ n : USize} {x : ColB o t n₁} {y : ColB o t n₂}
    {z : ColB o t n} (hn : n.toNat = n₁.toNat + n₂.toNat) (h : ColB.concat n x y = .ok z) {P₁ : Fin n₁.toNat → Prop}
    {P₂ : Fin n₂.toNat → Prop} (hx : ColB.OwnedOn x P₁) (hy : ColB.OwnedOn y P₂) :
    ColB.OwnedOn z fun c => if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩ := by
  cases o
  · trivial
  · have hx' : ∀ i, (P₁ i → Opt.get x i ≠ none) ∧ (¬P₁ i → Opt.get x i = Opt.filler t) := hx
    have hy' : ∀ i, (P₂ i → Opt.get y i ≠ none) ∧ (¬P₂ i → Opt.get y i = Opt.filler t) := hy
    intro c
    rw [Opt.concat_get hn h c]
    by_cases hc : c.1 < n₁.toNat
    · simp only [dif_pos hc]; exact hx' _
    · simp only [dif_neg hc]; exact hy' _

/-- A column `ColB.concat` answers is in the writers' layout: one `kscan` stream (`kscan_stream_closed`). -/
theorem ColB.valid_concat {o : Bool} {t : QAtomicType} {n₁ n₂ n : USize} {x : ColB o t n₁} {y : ColB o t n₂}
    {z : ColB o t n} (h : ColB.concat n x y = .ok z) : Enc.Valid n (ColB.enc z) := by
  cases o
  · change Arr.concat n x y = .ok z at h; unfold Arr.concat at h
    split at h; swap; · cases h
    rename_i hn; split at h; swap; · cases h
    rename_i w hw; split at h; swap; · cases h
    rename_i r hk; cases h
    have hc := kscan_stream_closed (s := t) hw (by rw [hw]; rfl) (n := n) (es := [(n₁, x.enc), (n₂, y.enc)])
      (by simp; exact ⟨x.wf, y.wf⟩) (by simp) (by simpa using hn)
    rw [hk] at hc; obtain ⟨e, hv, -⟩ := hc; cases e; exact hv
  · change Opt.concat n x y = .ok z at h; unfold Opt.concat at h
    split at h; swap; · cases h
    rename_i hn; split at h; swap; · cases h
    rename_i w hw; split at h; swap; · cases h
    rename_i r hk; cases h
    have hc := kscan_stream_closed (s := t) hw (by rw [hw]; rfl) (n := n) (es := [(n₁, x.enc), (n₂, y.enc)])
      (by simp; exact ⟨x.wf, y.wf⟩) (by simp) (by simpa using hn)
    rw [hk] at hc; obtain ⟨e, hv, -⟩ := hc; cases e; exact hv

/-- The pairs of `List.finRange (a + b)` that `G` keeps: those of the first `a` positions, then of the last `b`. -/
theorem filterMap_finRange_add {α : Type} {M a b : Nat} (h : M = a + b) (G : Fin M → Option α) :
    (List.finRange M).filterMap G = (List.finRange a).filterMap (fun j => G ⟨j.1, by omega⟩) ++
      (List.finRange b).filterMap (fun j => G ⟨a + j.1, by omega⟩) := by
  subst h
  simp only [List.finRange, List.ofFn_add, List.filterMap_append]
  congr 1
  · rw [show (List.ofFn fun i : Fin a => Fin.castLE (Nat.le_add_right a b) i) =
      (List.ofFn fun i : Fin a => i).map (fun j => ⟨j.1, by omega⟩) from
      List.ext_getElem (by simp) (fun _ _ _ => by simp), List.filterMap_map]; rfl
  · rw [show (List.ofFn fun i : Fin b => Fin.natAdd a i) =
      (List.ofFn fun i : Fin b => i).map (fun j => ⟨a + j.1, by omega⟩) from
      List.ext_getElem (by simp) (fun _ _ _ => by simp [Fin.natAdd]), List.filterMap_map]; rfl

/-- A word below `2^63` read signed is its `Nat`. -/
theorem toInt64_toInt {x : UInt64} (h : x.toNat < 2 ^ 63) : x.toInt64.toInt = x.toNat := by
  rw [show x.toInt64.toInt = x.toBitVec.toInt from rfl, BitVec.toInt]; simp only [UInt64.toNat_toBitVec]
  omega

/-- **`colPrefix (.add)` is the running sum**: where word `G` of `w` is `wN G`, word `G` of the answer is the sum of
`wN` over `0 … G`. -/
theorem colPrefix_add_sum {K : USize} {w P : Enc} (h : colPrefix .add K w = .ok P) (wN : Nat → Nat)
    (hw : ∀ G < K.toNat, (raw .i64 K w)[G]?.getD 0 = (wN G).toUInt64) :
    ∀ G < K.toNat, (raw .i64 K P)[G]?.getD 0 = ((List.range (G + 1)).map wN).sum.toUInt64 := by
  obtain ⟨-, -, hr⟩ := colPrefix_raw h
  intro G hG
  induction G with
  | zero =>
    have := hr 0 hG
    simp only [Op.eval, hw 0 hG, Except.ok.injEq] at this
    rw [← this]; simp
  | succ G ih =>
    have := hr (G + 1) hG
    rw [if_neg (by omega), Nat.add_sub_cancel, ih (by omega), hw _ hG] at this
    simp only [Op.eval, Except.ok.injEq] at this
    rw [← this]; simp only [List.range_succ, List.map_append, List.sum_append_nat, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]; exact (UInt64.ofNat_add _ _).symm

/-- `kscan`'s answer is a `foR` column. -/
theorem kscan_foR {op : Op} {rev : Bool} {s t : QAtomicType} {n : USize} {seg : Option Enc} {es : List (USize × Enc)}
    {pre post : List (Op × UInt64)} {r : Enc × Option UInt64} (h : kscan op rev s t n seg es pre post = .ok r) :
    ∃ md pk, r.1 = .foR md pk := by
  unfold kscan at h
  by_cases hd : kscanRefuses op n es pre post = true
  · simp only [hd, ↓reduceIte] at h; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  simp only [Except.ok.injEq] at h
  subst h; exact ⟨_, _, rfl⟩

/-- **A one-source `kscan .first` at no `seg` writes `chain post` of each word** (`colMap_chain` with one source): word `i`
of the answer is `chain post` of word `i` of `a`, a boolean answer's cut to its bit. -/
theorem kscan_first_chain {s t : QAtomicType} {n : USize} {a : Enc} {post : List (Op × UInt64)} {r : Enc × Option UInt64}
    (hs : kscanStream .first [(n, a)] [] post = false) (h : kscan .first false s t n none [(n, a)] [] post = .ok r) :
    (raw s n a).size = n.toNat ∧ (raw .i64 n r.1).size = n.toNat ∧ ∀ i < n.toNat, ∃ w,
      chain post ((raw s n a)[i]?.getD 0) = .ok w ∧ (raw .i64 n r.1)[i]? = some (if t = .u1 then w % 2 else w) := by
  have hr := h
  unfold kscan at hr
  by_cases hd : kscanRefuses .first n [(n, a)] [] post = true
  · simp only [hd, ↓reduceIte] at hr; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hr
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure, segAll] at hr
  split at hr; · cases hr
  rename_i cs hc
  split at hr; · cases hr
  rename_i ca cs' ns
  obtain ⟨-, hns, ws', hcc, hcs⟩ := kscanCols_lock hs (Or.inl rfl) hc
  simp only [if_neg (by decide : Op.first ≠ Op.null), List.take_zero, List.map_nil, List.length_nil, List.drop_zero,
    List.nil_append] at hcs
  cases hcs
  obtain ⟨hl, hP⟩ := mapM_chain (es := [a]) hcc
  rcases cs' with _ | ⟨_, _⟩ <;> try simp at hl
  obtain ⟨ha, -, hra⟩ := hP (a, ca) (by simp)
  split at hr; · cases hr
  rename_i out₀ hf
  split at hr; · cases hr
  rename_i out hp
  split at hr; · cases hr
  rename_i w' ht
  split at hr; · cases hr
  rename_i nl hnl
  simp only [Except.ok.injEq] at hr
  subst hns
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at hr
  have hfit := kscanStep_fits (t := t) (seg := none) hc (out.map fun v => if t = .u1 then v % 2 else v) .empty
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, ite_self] at hfit
  rw [← hr]; dsimp only at hfit ⊢; clear hr
  obtain ⟨hos, hrow⟩ := foldlM_kscanRow _ _ _ _ _ _ hf
  obtain ⟨hps, hpr⟩ := chainAll_ok hp
  have hW : (out.map fun v => if t = .u1 then v % 2 else v).size = n.toNat := by simp [hps, hos]
  refine ⟨ha, ?_, fun i hi => ?_⟩
  · rw [(wordsFoR_closed _ hW.symm _ t hfit _).2.1]; exact hW
  rw [(wordsFoR_closed _ hW.symm _ t hfit _).2.1]
  have hr := hrow i (by omega)
  rw [if_neg (fun hh => by simp [hi] at hh)] at hr
  simp only [List.map_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hr
  have hq := hpr i (by omega)
  have e : (raw s n a)[i]?.getD 0 = ca[i]?.getD 0 :=
    Except.ok.inj (by have := hra i hi; simpa only [chain, List.foldlM_nil, pure, Except.pure] using this)
  refine ⟨out[i]?.getD 0, ?_, ?_⟩
  · rw [e, hr]; simpa [Array.getElem?_eq_getElem (show i < out₀.size by omega)] using hq
  · simp [Array.getElem?_eq_getElem (show i < out.size by omega)]

/-- **A one-source `kscan .null` at no `seg` writes `chain post` of each null flag** (`kscan_first_chain` with `null`'s
first column the source's flags `foRNuls`): word `i` of the answer is `chain post` of row `i`'s flag. -/
theorem kscan_null_chain {s t : QAtomicType} {n : USize} {a : Enc} {post : List (Op × UInt64)} {r : Enc × Option UInt64}
    (hs : kscanStream .null [(n, a)] [] post = false) (h : kscan .null false s t n none [(n, a)] [] post = .ok r) :
    (raw .i64 n r.1).size = n.toNat ∧ ∀ i < n.toNat, ∃ w,
      chain post ((foRNuls n a)[i]?.getD 0) = .ok w ∧ (raw .i64 n r.1)[i]? = some (if t = .u1 then w % 2 else w) := by
  have hr := h
  unfold kscan at hr
  by_cases hd : kscanRefuses .null n [(n, a)] [] post = true
  · simp only [hd, ↓reduceIte] at hr; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hr
  simp only [hd, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure, segAll] at hr
  split at hr; · cases hr
  rename_i cs hc
  split at hr; · cases hr
  rename_i ca cs' ns
  obtain ⟨-, hns, ws', hcc, hcs⟩ := kscanCols_lock hs (Or.inl rfl) hc
  obtain ⟨hl, -⟩ := mapM_chain (es := [a]) hcc
  rcases ws' with _ | ⟨w0, _ | ⟨_, _⟩⟩ <;> try simp at hl
  simp only [if_pos rfl, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.drop_succ_cons, List.drop_zero, List.singleton_append, List.cons.injEq] at hcs
  obtain ⟨rfl, rfl⟩ := hcs
  split at hr; · cases hr
  rename_i out₀ hf
  split at hr; · cases hr
  rename_i out hp
  split at hr; · cases hr
  rename_i w' ht
  split at hr; · cases hr
  rename_i nl hnl
  simp only [Except.ok.injEq] at hr
  subst hns
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte] at hr
  have hfit := kscanStep_fits (t := t) (seg := none) hc (out.map fun v => if t = .u1 then v % 2 else v) .empty
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, ite_self] at hfit
  rw [← hr]; dsimp only at hfit ⊢; clear hr
  obtain ⟨hos, hrow⟩ := foldlM_kscanRow _ _ _ _ _ _ hf
  obtain ⟨hps, hpr⟩ := chainAll_ok hp
  have hW : (out.map fun v => if t = .u1 then v % 2 else v).size = n.toNat := by simp [hps, hos]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [(wordsFoR_closed _ hW.symm _ t hfit _).2.1]; exact hW
  rw [(wordsFoR_closed _ hW.symm _ t hfit _).2.1]
  have hr := hrow i (by omega)
  rw [if_neg (fun hh => by simp [hi] at hh)] at hr
  simp only [↓reduceIte, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.nil_append, List.append_eq, List.map_id', List.map_id,
    List.map_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hr
  have hq := hpr i (by omega)
  refine ⟨out[i]?.getD 0, ?_, ?_⟩
  · rw [hr]; simpa [Array.getElem?_eq_getElem (show i < out₀.size by omega)] using hq
  · simp [Array.getElem?_eq_getElem (show i < out.size by omega)]

/-- `colPrefixN`'s column is `colPrefix`'s. -/
theorem colPrefixN_prefix {op : Op} {n : USize} {a P : Enc} {c : Nat} (h : colPrefixN op n a = .ok (P, c)) :
    colPrefix op n a = .ok P := by
  unfold colPrefixN at h; unfold colPrefix; simp only [bind, Except.bind] at h ⊢; split at h; · cases h
  rename_i z hz
  split at h; · cases h
  rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢; exact h.1

/-- **`colPrefixN`'s count is the last word** (`kscan_last`): `x` where the last of the `K` words is `x < 2^63`, `0` at
`K = 0`. -/
theorem colPrefixN_eq {op : Op} {K : USize} {a P : Enc} {c : Nat} (h : colPrefixN op K a = .ok (P, c))
    (ho : op ≠ .first := by decide) (hn : op ≠ .null := by decide) (hF : op.nulFold = none ∨ hasNul a = false := by nulfree)
    {x : Nat} (hx : x < 2 ^ 63) (hl : 0 < K.toNat → (raw .i64 K P)[K.toNat - 1]?.getD 0 = x.toUInt64)
    (h0 : K.toNat = 0 → x = 0) : c = x := by
  have hs := (colPrefix_raw (colPrefixN_prefix h) ho hn hF).2.1
  unfold colPrefixN at h; simp only [bind, Except.bind] at h; split at h; · cases h
  rename_i z hz
  split at h; · cases h
  rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have hk := kscan_last (show QAtomicType.i64.width = some 8 from rfl) (kscanStream_ne ho _ _ _) (colPrefix_hF hz hF) hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hk
  rcases Nat.eq_zero_or_pos K.toNat with h0' | hk0
  · have : r.2 = none := by rw [hk, h0', Nat.zero_sub]; exact Array.getElem?_eq_none (by omega)
    rw [this, h0 h0']; simp [foldCount]
  · rw [foldCount, hk, hl hk0, ← Int64.toNat_toInt,
      toInt64_toInt (by rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]; omega), UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    simp

/-- **`Arr.pos n` holds the positions**: row `c` is `c`. -/
theorem Arr.pos_get {n : USize} {P : Arr .i64 n} (h : Arr.pos n = .ok P) (c : Fin n.toNat) :
    P.get c = c.1.toUInt64.toInt64 := by
  cases h
  rw [Arr.get_i64]
  show ((Enc.raw .i64 n (.pos : Enc))[c.1]?.getD 0).toInt64 = _
  simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, c.2, if_true, Option.map_some, Option.getD_some]

/-- The `Int64` at position `i` of `Arr.pos m` is `i`. -/
theorem Arr.pos_row_toInt {m : USize} {P : Arr .i64 m} (hP : Arr.pos m = .ok P) (hm : m.toNat < 2 ^ 63)
    (i : Fin m.toNat) : (ValsB.row (o := false) (A := .long) P i).toInt = i.1 := by
  have e : ValsB.row (o := false) (A := .long) P i = P.get i := Vals.row_atom (t := .i64) P i
  rw [e, Arr.pos_get hP i]
  have h1 : i.1.toUInt64.toNat = i.1 := by have := i.2; simp [Nat.toUInt64]; omega
  have h2 : (i.1.toUInt64.toInt64).toBitVec = i.1.toUInt64.toBitVec := rfl
  rw [← Int64.toInt_toBitVec, h2, BitVec.toInt_eq_toNat_cond]
  have h3 : i.1.toUInt64.toBitVec.toNat = i.1 := h1
  have h4 := i.2
  rw [h3]; split <;> omega

/-- An `Arr` whose encoding is `pos` is `Arr.pos`'s. -/
theorem Arr.pos_of_isPos {m : USize} {x : Arr .i64 m} (h : (Arr.enc x).isPos = true) : Arr.pos m = .ok x := by
  obtain ⟨e, he⟩ := x; cases e <;> simp [Arr.enc, Enc.isPos] at h; rfl

/-- **`Arr.pos n` read as positions**: row `c` clamped into `n` rows is `c`, `n` at most `2^63`. -/
theorem Arr.pos_clamp {n : USize} {P : Arr .i64 n} (h : Arr.pos n = .ok P) (hn : n.toNat ≤ 2 ^ 63) (c : Fin n.toNat)
    (h0 : 0 < n.toNat) : clampFin (P.get c) n.toNat h0 = c := by
  have hc : (c.1.toUInt64).toNat = c.1 := by
    have := c.2; have := n.toNat_lt_size; have := USize.size_le; simp; omega
  rw [Arr.pos_get h c]
  exact (clampFin_word h0 (by rw [hc]; exact c.2) hn).trans (Fin.ext hc)

/-- **Every row of `tagCol n s` is `s`**: the positions through `[(.and, 0), (.or, s)]`, cut to the bit. -/
theorem tagCol_get {n : USize} {s : Bool} {tag : Arr .u1 n} (h : tagCol n s = .ok tag) (k : Fin n.toNat) :
    tag.get k = s := by
  have hc := colArr_ok h
  obtain ⟨a, ha, he⟩ := Arr.get_u1 tag k
  obtain ⟨v, ev, hv⟩ := colMap_first_chain hc k.1 k.2
  rw [ha] at hv
  simp [chain, Op.eval, bind, Except.bind, pure, Except.pure] at ev
  simp only [if_true, Option.some.injEq] at hv
  subst ev; subst hv
  cases s <;> cases hg : tag.get k <;> rw [hg] at he <;> revert he <;> decide

/-- **A boolean column `noneK` passes is all `false`**: `Arr.zeroK` leaves every word `0`, and a `true` row's word is
`1` (`Arr.get_u1`). -/
theorem Arr.noneK_get {n : USize} {what : String} {b : Arr .u1 n} (h : b.noneK what = .ok ()) (i : Fin n.toNat) :
    b.get i = false := by
  unfold Arr.noneK at h
  rcases hz0 : Arr.zeroK b with _ | ⟨_ | _, hzf⟩ <;> simp only [hz0] at h <;> try cases h
  · have hz := hzf rfl i.1
    obtain ⟨a, ha, e⟩ := Arr.get_u1 b i
    have hw := b.wf
    cases hg : b.get i; · rfl
    rw [hg] at e; subst e
    exfalso
    cases hc : b.enc with
    | pos => rw [hc] at hw; simp [Enc.WF] at hw
    | foR md pk =>
      rw [hc] at hz ha
      simp only [Enc.raw, QAtomicType.width, Array.getElem?_map, Array.getElem?_range, i.2, if_true,
        Option.map_some, Option.getD_some, Option.some.injEq] at hz ha
      have h1 := congrArg UInt64.toNat ha
      have h2 := congrArg UInt64.toNat hz
      simp at h1 h2
      omega

/-- **`colMap` of two columns under an op that orders null** (`Op.nulFold = some (b, fill)`), nulls included: the answer
is `Enc.WF` and row `i` has the flag `b` folds of the sources' flags (`kscan_nul_row`; `0` and `0` where neither holds a
null, `colMap_closed`) and, where that flag is `0`, the word `chain post (op (rdFill a) (rdFill c))`. `hm`: no such word
is `2^63`, or no row is null (else the writer turns that word into a null). -/
theorem colMap_nul_row {op b : Op} {fill : UInt64} (hnf : op.nulFold = some (b, fill)) (hb : b.eval 0 0 = .ok 0)
    {n : USize} {a c o : Enc} {post : List (Op × UInt64)} (hWa : Enc.WF .i64 n a) (hWc : Enc.WF .i64 n c)
    (hs : kscanStream op [(n, a), (n, c)] [] post = false) (h : colMap op n a c .i64 .i64 [] post = .ok o)
    (hm : (∀ i < n.toNat, b.eval (rdNul n a i) (rdNul n c i) = .ok 0 →
        (op.eval (rdFill fill .i64 n a i) (rdFill fill .i64 n c i) >>= chain post) ≠ .ok 0x8000000000000000) ∨
      ∀ i < n.toNat, b.eval (rdNul n a i) (rdNul n c i) = .ok 0) :
    Enc.WF .i64 n o ∧ ∀ i < n.toNat, ∃ nl, b.eval (rdNul n a i) (rdNul n c i) = .ok nl ∧
      (foRNuls n o)[i]? = some (if nl != 0 then 1 else 0) ∧ (nl = 0 → ∃ w, (raw .i64 n o)[i]? = some w ∧
        (op.eval (rdFill fill .i64 n a i) (rdFill fill .i64 n c i) >>= chain post) = .ok w) := by
  have hWs : ∀ p ∈ [(n, a), (n, c)], Enc.WF .i64 p.1 p.2 := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption
  by_cases hN : hasNul a = true ∨ hasNul c = true
  · have hex : ∃ p ∈ [(n, a), (n, c)], hasNul p.2 = true := by
      rcases hN with hN | hN
      · exact ⟨(n, a), by simp, hN⟩
      · exact ⟨(n, c), by simp, hN⟩
    unfold colMap at h; simp only [bind, Except.bind] at h
    split at h; · cases h
    rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨out, nl, hos, hnl, hr1, hV, hF, p, ps, hes, hrow⟩ :=
      kscan_nul_row hnf (by decide : (QAtomicType.i64).width = some 8) (by decide) hs hWs hex hr
    simp only [List.cons.injEq] at hes; obtain ⟨rfl, rfl, -⟩ := hes
    refine ⟨hF, fun i hi => ?_⟩
    obtain ⟨hv, hn1, hn2, -⟩ := hrow i hi
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_pure] at hn1 hv
    have hw : nl[i]?.getD 0 = 0 →
        cutBit .i64 (out[i]?.getD 0) ≠ 0x8000000000000000 ∨ ∀ j < n.toNat, nl[j]?.getD 0 = 0 := fun h0 => by
      rcases hm with hm | hm
      · refine .inl fun e => hm i hi (h0 ▸ hn1) ?_
        simp only [cutBit, if_neg (by decide : QAtomicType.i64 ≠ .u1)] at e
        rw [← e]; exact hv
      · refine .inr fun j hj => ?_
        have h1 := (hrow j hj).2.1
        simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, bind_pure] at h1
        exact Except.ok.inj (h1.symm.trans (hm j hj))
    refine ⟨nl[i]?.getD 0, hn1, hn2 hw, fun h0 => ?_⟩
    have hbit : ∀ j < n.toNat, Column.bitAt (nulMap nl) j = (nl[j]?.getD 0 != 0) := fun j hj => by
      rw [nulMap, bitAt_packOf _ _ _ (show j < nl.size by omega)]
    have hi' : i < (out.map (cutBit .i64)).size := by simpa [hos] using hi
    have h2 := raw_wordsFoR_of_bit .i64 (out.map (cutBit .i64)) (nulMap nl) (m := n) (by simp [hos]) i hi'
      (by rw [hbit i hi, h0]; rfl) (by
        rcases hw h0 with h | h
        · left
          rw [Array.getElem?_eq_getElem (show i < out.size by omega), Option.getD_some] at h
          rwa [Array.getElem_map]
        · refine .inr fun j hj => ?_
          have hj' : j < n.toNat := by simpa [hos] using hj
          rw [hbit j hj', h j hj']; rfl)
    rw [← hr1] at h2
    refine ⟨out[i]?.getD 0, ?_, hv⟩
    rw [h2]; simp only [Array.getElem_map, cutBit, if_neg (by decide : QAtomicType.i64 ≠ .u1),
      Array.getElem?_eq_getElem (show i < out.size by omega), Option.getD_some]
  · have hNa : hasNul a = false := by simp_all
    have hNc : hasNul c = false := by simp_all
    have hF : op.nulFold = none ∨ ∀ p ∈ [(n, a), (n, c)], hasNul p.2 = false := Or.inr fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption
    have hn : op ≠ .null := by rintro rfl; simp [Op.nulFold] at hnf
    have hC := colMap_closed hs h hF
    obtain ⟨-, -, -, hrow⟩ := colMap_chain h hs hn hF
    refine ⟨hC.2.1, fun i hi => ?_⟩
    have hra : rdNul n a i = 0 := by simp [rdNul, Verify.foRNuls_plain hWa hNa hi]
    have hrc : rdNul n c i = 0 := by simp [rdNul, Verify.foRNuls_plain hWc hNc hi]
    refine ⟨0, by rw [hra, hrc]; exact hb, by rw [Verify.foRNuls_plain hC.2.1 hC.2.2 hi]; rfl, fun _ => ?_⟩
    obtain ⟨x', y', v, w, hx, hy, hv, hw, ho⟩ := hrow i hi
    simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hx hy
    subst hx hy
    refine ⟨w, by rw [ho, if_neg (by decide : QAtomicType.i64 ≠ .u1)], ?_⟩
    simp only [rdFill, hra, hrc, bne_self_eq_false, Bool.false_eq_true, if_false, hv]
    exact hw

/-- A null row of an `i64` column reads `default`, `i64` min (`Dep.Carrier.null`). -/
theorem ColB.get_null {n : USize} {x : Opt .i64 n} {i : Fin n.toNat} (h : x.get i = none) :
    (ColB.get (o := true) x i).toInt = -2 ^ 63 := by
  simp only [ColB.get, h]; decide

/-- **`max x w` of a nullable `i64` column is a plain column** (`colMap_nul_row`: a null reads `i64` min, which `max`
lifts to `w`): `ColB.get x` clamped below at `w`. -/
theorem Opt.maxConst {n : USize} (x : Opt .i64 n) {w : UInt64} {z s : Enc} (hz : colConst n w = .ok z)
    (h : colMap .max n x.enc z = .ok s) : ∃ a : Arr .i64 n, a.enc = s ∧
      ∀ i : Fin n.toNat, (a.get i).toInt = max (ColB.get (o := true) x i).toInt w.toInt64.toInt := by
  obtain ⟨hzW, hzN⟩ := colConst_plain hz
  have hs : kscanStream .max [(n, x.enc), (n, z)] [] [] = false := by simp [kscanStream]
  have hz0 : ∀ i < n.toNat, rdNul n z i = 0 := fun i hi => by simp [rdNul, Verify.foRNuls_plain hzW hzN hi]
  obtain ⟨hW, hrow⟩ := colMap_nul_row (b := .and) (fill := 0x8000000000000000) rfl (by simp [Op.eval]) x.wf hzW hs h
    (.inr fun i hi => by rw [hz0 i hi]; simp [Op.eval])
  have hnl : ∀ i < n.toNat, ∀ nl, (Op.and).eval (rdNul n x.enc i) (rdNul n z i) = .ok nl → nl = 0 := fun i hi nl h1 => by
    rw [hz0 i hi] at h1; simp only [Op.eval, UInt64.and_zero, Except.ok.injEq] at h1; exact h1.symm
  have hfl : ∀ i < n.toNat, (foRNuls n s)[i]? = some 0 := fun i hi => by
    obtain ⟨nl, h1, h2, -⟩ := hrow i hi
    rw [h2, hnl i hi nl h1]; rfl
  have hN : hasNul s = false := by
    refine Classical.byContradiction fun hc => ?_
    have hc' : hasNul s = true := by simpa using hc
    rw [Verify.hasNul_flags hW] at hc'
    simp only [Array.any_eq_true] at hc'
    obtain ⟨j, hj, hne⟩ := hc'
    have hj' : j < n.toNat := by rwa [Verify.foRNuls_size] at hj
    have := hfl j hj'
    rw [Array.getElem?_eq_getElem hj] at this
    simp only [Option.some.injEq] at this
    simp [this] at hne
  refine ⟨Arr.mk s hW hN, rfl, fun i => ?_⟩
  obtain ⟨nl, h1, h2, h3⟩ := hrow i.1 i.2
  obtain ⟨v, hw, hv⟩ := h3 (hnl i.1 i.2 nl h1)
  rw [Arr.get_i64]
  show ((raw .i64 n s)[i.1]?.getD 0).toInt64.toInt = _
  rw [hw, Option.getD_some]
  have hzr : rdFill 0x8000000000000000 .i64 n z i.1 = w := by
    simp [rdFill, hz0 i.1 i.2, colConst_raw hz, Array.getElem?_replicate, i.2]
  rw [hzr] at hv
  simp only [Op.eval, chain, List.foldlM_nil, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hv
  have hi : ∀ x, Op.i x = x.toInt64 := fun _ => rfl
  -- `max` of two words is the larger read signed
  have hmax : ∀ u, (if Op.i u < Op.i w then w else u).toInt64.toInt = max u.toInt64.toInt w.toInt64.toInt := by
    intro u; split
    · rename_i hlt; have := Int64.lt_iff_toInt_lt.1 hlt; simp only [hi] at this; omega
    · rename_i hlt
      have : ¬ u.toInt64.toInt < w.toInt64.toInt := fun hh => hlt (by simp only [hi]; exact Int64.lt_iff_toInt_lt.2 hh)
      omega
  by_cases hn : (foRNuls n x.enc)[i.1]? = some 0
  · have hr0 : rdNul n x.enc i.1 = 0 := by simp [rdNul, hn]
    simp only [rdFill, hr0, bne_self_eq_false, Bool.false_eq_true, if_false] at hv
    rw [ColB.get_i64 (o := true) x hn, ← hv]
    exact hmax _
  · have hr1 : rdNul n x.enc i.1 ≠ 0 := fun h0' => hn (by
      rw [foRNuls_bit n x.enc i.2]; simp [rdNul] at h0'; simp [h0'])
    have hnul : x.isNul i = true := by
      cases hh : x.isNul i
      · exact absurd ((Opt.isNul_eq_false x i).1 hh) hn
      · rfl
    simp only [rdFill, bne_iff_ne, ne_eq, hr1, not_false_eq_true, if_true] at hv
    have hg := ColB.get_null (x := x) (i := i) (by rw [Opt.get_ne x i (by decide : QAtomicType.i64 ≠ .general), hnul]; rfl)
    rw [← hv, hmax, hg, show ((0x8000000000000000 : UInt64).toInt64).toInt = -2 ^ 63 by decide]

/-- **`ColB.bound w`**: a row reads `max` of itself and `w` (`Opt.maxConst`), or itself where no row is null. -/
theorem ColB.bound_get {o : Bool} {n : USize} {w : UInt64} {x : ColB o .i64 n} {y : Arr .i64 n}
    (h : ColB.bound w x = .ok y) (i : Fin n.toNat) :
    (ColB.get (o := false) y i).toInt = max (ColB.get x i).toInt w.toInt64.toInt ∨
      (o = false ∧ ColB.get (o := false) y i = ColB.get x i) := by
  cases o
  · simp only [ColB.bound, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .inr ⟨rfl, rfl⟩
  · simp only [ColB.bound, bind, Except.bind] at h
    split at h; · cases h
    rename_i z hz
    split at h
    · rename_i r hr
      obtain ⟨a, ha, hga⟩ := Opt.maxConst x hz (s := r.1)
        (by simp only [colMap, hr, bind, Except.bind, pure, Except.pure])
      have hy : y.enc = r.1 := by
        unfold Enc.toArr at h
        split at h
        · cases h
        · rename_i m _
          rcases hz : Arr.zeroK m with _ | ⟨_ | _, _⟩ <;> simp only [hz] at h <;> cases h
          rfl
      have : y = a := Subtype.ext (hy.trans ha.symm)
      subst this; exact .inl (hga i)
    · cases h

/-- **A row `cellBadMask` leaves `false` is a slice of the payload**: its three compares are `0`, read back through
`colMap_get`/`colMap_first_chain` to the elements (`Arr.get_i64`). -/
theorem cellBadMask_get {n m : USize} {lo hi : Arr .i64 n} {b : Arr .u1 n} (h : cellBadMask m lo hi = .ok b)
    (i : Fin n.toNat) (hbi : b.get i = false) :
    0 ≤ (lo.get i).toInt ∧ (lo.get i).toInt ≤ (hi.get i).toInt ∧ (hi.get i).toInt ≤ (m.toNat : Int) := by
  simp only [cellBadMask, bind, Except.bind] at h
  split at h; · cases h
  rename_i b₁ h₁
  split at h; · cases h
  rename_i b₂ h₂
  split at h; · cases h
  rename_i b₃ h₃
  split at h; · cases h
  rename_i b₁₂ h₁₂
  unfold colArr at h
  split at h
  case h_2 => cases h
  rename_i o ho
  have hbe : b.enc = o := by cases h; rfl
  obtain ⟨a, ha, e⟩ := Arr.get_u1 b i
  rw [hbi] at e; rw [hbe] at ha; subst e
  obtain ⟨-, r⟩ := colMap_get ho
  obtain ⟨-, r₁₂⟩ := colMap_get h₁₂
  obtain ⟨-, r₂⟩ := colMap_get h₂
  obtain ⟨v, hv, hov⟩ := r i.1 i.2
  obtain ⟨v₁₂, hv₁₂, ho₁₂⟩ := r₁₂ i.1 i.2
  obtain ⟨v₂, hv₂, ho₂⟩ := r₂ i.1 i.2
  obtain ⟨w₁, hw₁, ho₁⟩ := colMap_first_chain h₁ i.1 i.2
  obtain ⟨w₃, hw₃, ho₃⟩ := colMap_first_chain h₃ i.1 i.2
  rw [ho₁₂, ho₃] at hv
  rw [ho₁, ho₂] at hv₁₂
  rw [hov] at ha
  rw [Arr.get_i64 lo i, Arr.get_i64 hi i]
  simp only [chain, List.foldlM_cons, List.foldlM_nil, Op.eval, pure, Except.pure, bind, Except.bind,
    Except.ok.injEq, Option.getD_some, Option.some.injEq, ↓reduceIte] at hw₁ hw₃ hv hv₁₂ hv₂ ha
  subst hw₁ hw₃ hv hv₁₂ hv₂
  have key : ∀ c₁ c₂ c₃ : Bool, ((Op.w c₁ % 2 ||| Op.w c₂ % 2) % 2 ||| Op.w c₃ % 2) % 2 =
      (if false = true then 1 else 0) → c₁ = false ∧ c₂ = false ∧ c₃ = false := by decide
  obtain ⟨k₁, k₂, k₃⟩ := key _ _ _ ha
  -- the cut bound `M` read signed is itself: it is below `2^63`
  have hM : ((min m.toNat (2 ^ 63 - 1)).toUInt64).toInt64.toInt = (min m.toNat (2 ^ 63 - 1) : Nat) := by
    have hw : ((min m.toNat (2 ^ 63 - 1)).toUInt64).toNat = min m.toNat (2 ^ 63 - 1) := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    rw [Int64.toInt, UInt64.toInt64, Int64.toBitVec]
    simp only [BitVec.toInt]
    have : ((min m.toNat (2 ^ 63 - 1)).toUInt64).toBitVec.toNat = ((min m.toNat (2 ^ 63 - 1)).toUInt64).toNat := rfl
    omega
  simp only [decide_eq_false_iff_not, Op.i, Int64.lt_iff_toInt_lt, Int.not_lt, hM] at k₁ k₂ k₃
  have h0 : ((0 : UInt64).toInt64).toInt = 0 := rfl
  omega

/-- `Opt.fillerOk` tests for `Opt.filler`. -/
theorem Opt.fillerOk_eq {t : QAtomicType} {v : Option (El t)} (h : Opt.fillerOk t v = true) : v = Opt.filler t := by
  cases t
  case general =>
    cases v with
    | none => simp [Opt.fillerOk] at h
    | some w => rfl
  all_goals (cases v <;> simp_all [Opt.fillerOk, Opt.filler])

/-- **`ColB.ownedOk` decides `ColB.OwnedOn`** over the rows `Q` that `P` holds. -/
theorem ColB.ownedOk_on {o : Bool} {t : QAtomicType} {n : USize} (x : ColB o t n) {P : Fin n.toNat → Bool}
    {Q : Fin n.toNat → Prop} (hQ : ∀ i, Q i ↔ P i = true) (h : ColB.ownedOk x P = true) : ColB.OwnedOn x Q := by
  cases o
  · trivial
  · simp only [ColB.ownedOk, List.all_eq_true, List.mem_finRange, true_implies] at h
    intro i
    have hi := h i
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · rw [(hQ i).1 hq] at hi; simpa [Option.isSome_iff_ne_none] using hi
    · have hp : P i = false := by
        cases hp : P i
        · rfl
        · exact absurd ((hQ i).2 hp) hq
      rw [hp] at hi; simp only [Bool.false_eq_true, ↓reduceIte] at hi
      exact Opt.fillerOk_eq hi

/-- **`ColB.ownedOkK` passes only where `ColB.ownedOk` holds** of `P`'s rows: a row of the `.eq` mask is `0`
(`Arr.noneK_get`), so `P` and the null flag (`Opt.nulMask_get`) differ there. -/
theorem ColB.ownedOkK_ok {o : Bool} {t : QAtomicType} {n : USize} {x : ColB o t n} {P : Arr .u1 n}
    (h : ColB.ownedOkK x P = .ok ()) : ColB.ownedOk x (fun i => P.get i) = true := by
  cases o
  · rfl
  · simp only [ColB.ownedOkK, bind, Except.bind] at h
    split at h; · cases h
    rename_i m hm
    simp only [ColB.ownedOk, List.all_eq_true, List.mem_finRange, true_implies]
    intro i
    have hn := Opt.nulMask_get x hm i
    split at h
    · rename_i hg; subst hg
      rw [Arr.noneK_get h i] at hn
      rw [Opt.get_eq, ← hn]; split <;> rfl
    · rename_i hg
      split at h; · cases h
      rename_i c hc
      unfold colArr at hc
      split at hc
      case h_2 => cases hc
      rename_i e he
      have hce : c.enc = e := by cases hc; rfl
      obtain ⟨a, ha, ea⟩ := Arr.get_u1 c i
      rw [Arr.noneK_get h i] at ea; rw [hce] at ha; subst ea
      obtain ⟨-, r⟩ := colMap_get he
      obtain ⟨v, hv, hov⟩ := r i.1 i.2
      obtain ⟨p, hp, ep⟩ := Arr.get_u1 P i
      obtain ⟨q, hq, eq⟩ := Arr.get_u1 m i
      rw [hp, hq] at hv; rw [hov] at ha
      simp only [Op.eval, Option.getD_some, Except.ok.injEq] at hv
      simp only [Option.some.injEq, ↓reduceIte] at ha
      subst hv ep eq
      rw [hn] at ha
      rw [Opt.get_eq]
      rcases Bool.eq_false_or_eq_true (P.get i) with hP | hP <;>
        rcases Bool.eq_false_or_eq_true (x.isNul i) with hN | hN <;> simp only [hP, hN] at ha ⊢ <;>
        first | exact absurd ha (by decide) | (cases t <;> simp_all [Opt.fillerOk])

/-- **A boolean map of two boolean columns, row by row**: row `i` of `c` is `op` of `P`'s and `Q`'s rows as words, through
`post`, cut to its bit (`colMap_chain`, `Arr.get_u1`). -/
theorem colArr_u1_get {op : Op} {n : USize} {P Q c : Arr .u1 n} {post : List (Op × UInt64)} {hs hF}
    (h : colArr op n P.enc Q.enc .u1 .i64 [] post hs hF = .ok c) (hn : op ≠ .null) (i : Fin n.toNat) :
    ∃ v w, op.eval (Op.w (P.get i)) (Op.w (Q.get i)) = .ok v ∧ chain post v = .ok w ∧ Op.w (c.get i) = w % 2 := by
  unfold colArr at h
  split at h
  case h_2 => cases h
  rename_i o ho
  have hce : c.enc = o := by cases h; rfl
  obtain ⟨x, y, v, w, hx, hy, hv, hw, hoi⟩ := (colMap_chain ho hs hn hF).2.2.2 i.1 i.2
  obtain ⟨a, ha, ea⟩ := Arr.get_u1 c i
  obtain ⟨p, hp, ep⟩ := Arr.get_u1 P i
  obtain ⟨q, hq, eq⟩ := Arr.get_u1 Q i
  rw [hce, hoi] at ha
  simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq, hp, hq, Option.getD_some] at hx hy
  simp only [Option.some.injEq, ↓reduceIte] at ha
  subst hx hy ep eq
  exact ⟨v, w, hv, hw, by rw [ha, ea]; rfl⟩

/-- **`cellsBoundsOkK` passes only where `cellsBoundsOk` holds** of `P`'s rows: the bounds owned (`ColB.ownedOkK_ok`),
and a row of `P` is `false` in `cellBadMask` (`Arr.noneK_get`) of the bounds, which read as `ColB.get` reads them
(`ColB.bound_get` at `i64` min, below every value). -/
theorem cellsBoundsOkK_ok {o : Bool} {n m : USize} {lo hi : ColB o .i64 n} {P : Arr .u1 n}
    (h : cellsBoundsOkK m lo hi P = .ok ()) : cellsBoundsOk m lo hi (fun i => P.get i) = true := by
  simp only [cellsBoundsOkK, bind, Except.bind] at h
  split at h; · cases h
  rename_i u₁ h₁
  split at h; · cases h
  rename_i u₂ h₂
  split at h; · cases h
  rename_i l hl
  split at h; · cases h
  rename_i r hr
  split at h; · cases h
  rename_i b hb
  split at h; · cases h
  rename_i c hc
  simp only [cellsBoundsOk, ColB.ownedOkK_ok h₁, ColB.ownedOkK_ok h₂, Bool.true_and, List.all_eq_true,
    List.mem_finRange, true_implies]
  intro i
  have hc0 := Arr.noneK_get h i
  obtain ⟨v, w, hv, hw, e⟩ := colArr_u1_get hc (by decide) i
  simp only [Op.eval, chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hv hw
  subst hv hw
  cases hP : P.get i
  · simp
  · have hbi : b.get i = false := by
      revert e; rcases Bool.eq_false_or_eq_true (b.get i) with hB | hB <;> simp only [hP, hB, hc0] <;>
        first | (intro e; exact absurd e (by decide)) | (intro _; trivial)
    have bnd : ∀ {x : ColB o .i64 n} {y : Arr .i64 n}, ColB.bound 0x8000000000000000 x = .ok y →
        (y.get i).toInt = (ColB.get x i).toInt := fun {x _} hx => by
      rcases ColB.bound_get hx i with e | ⟨-, e⟩
      · have := Int64.le_toInt (ColB.get x i)
        rw [show ((0x8000000000000000 : UInt64).toInt64).toInt = -2 ^ 63 by decide] at e
        exact e.trans (by omega)
      · exact congrArg Int64.toInt e
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
    rw [← bnd hl, ← bnd hr]
    exact cellBadMask_get hb i hbi

/-- **`sumCellsOkK` passes only where `sumCellsOk` holds** of `P`'s rows, each summand's kernel check implying its
own (`hx`, `hy`). -/
theorem sumCellsOkK_ok {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    {cx : {l : USize} → va l → (Fin l.toNat → Bool) → Bool} {cy : {l : USize} → vb l → (Fin l.toNat → Bool) → Bool}
    {cxK : {l : USize} → va l → Arr .u1 l → Except String Unit} {cyK : {l : USize} → vb l → Arr .u1 l → Except String Unit}
    (hx : ∀ x (P : Arr .u1 n), cxK x P = .ok () → cx x (fun i => P.get i) = true)
    (hy : ∀ y (P : Arr .u1 n), cyK y P = .ok () → cy y (fun i => P.get i) = true) {P : Arr .u1 n} :
    (v : SV va vb n bd) → sumCellsOkK cxK cyK P v = .ok () → sumCellsOk cx cy (fun i => P.get i) v = true
  | .opt _ x, h => by
    simp only [sumCellsOkK, bind, Except.bind] at h
    split at h; · cases h
    rename_i m hm
    split at h; · cases h
    rename_i c hc
    simp only [sumCellsOk, List.all_eq_true, List.mem_finRange, true_implies]
    intro i
    obtain ⟨v, w, hv, hw, e⟩ := colArr_u1_get hc (by decide) i
    have h0 := Arr.noneK_get h i
    rw [Opt.get_eq, ← Opt.nulMask_get x hm i]
    simp only [Op.eval, chain, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hv hw
    subst hv hw
    revert e
    rcases Bool.eq_false_or_eq_true (P.get i) with hP | hP <;>
      rcases Bool.eq_false_or_eq_true (m.get i) with hN | hN <;> simp only [hP, hN, h0] <;>
      first | (intro e; exact absurd e (by decide)) | (intro _; simp)
  | .gen _ tag x y, h => by
    simp only [sumCellsOkK, bind, Except.bind] at h
    split at h; · cases h
    rename_i c hc
    split at h; · cases h
    rename_i u₁ hc0
    split at h; · cases h
    rename_i d hd
    split at h; · cases h
    rename_i u₂ hdx
    split at h; · cases h
    rename_i e he
    have hgt : (fun i => d.get i) = fun i => P.get i && !tag.get i := funext fun i => by
      obtain ⟨v, w, hv, hw, ee⟩ := colArr_u1_get hd (by decide) i
      simp only [Op.eval, chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hv hw
      subst hv hw; revert ee
      rcases Bool.eq_false_or_eq_true (P.get i) with hP | hP <;>
        rcases Bool.eq_false_or_eq_true (tag.get i) with hN | hN <;>
        rcases Bool.eq_false_or_eq_true (d.get i) with hD | hD <;> simp only [hP, hN, hD] <;> decide
    have hand : (fun i => e.get i) = fun i => P.get i && tag.get i := funext fun i => by
      obtain ⟨v, w, hv, hw, ee⟩ := colArr_u1_get he (by decide) i
      simp only [Op.eval, chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hv hw
      subst hv hw; revert ee
      rcases Bool.eq_false_or_eq_true (P.get i) with hP | hP <;>
        rcases Bool.eq_false_or_eq_true (tag.get i) with hN | hN <;>
        rcases Bool.eq_false_or_eq_true (e.get i) with hD | hD <;> simp only [hP, hN, hD] <;> decide
    simp only [sumCellsOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · obtain ⟨v, w, hv, hw, ee⟩ := colArr_u1_get hc (by decide) i
      have h0 := Arr.noneK_get (show c.noneK _ = .ok () by cases u₁; exact hc0) i
      simp only [Op.eval, chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hv hw
      subst hv hw; revert ee
      rcases Bool.eq_false_or_eq_true (P.get i) with hP | hP <;>
        rcases Bool.eq_false_or_eq_true (tag.get i) with hN | hN <;> simp only [hP, hN, h0] <;> decide
    · have := hx x d (by cases u₂; exact hdx)
      rwa [hgt] at this
    · have := hy y e h
      rwa [hand] at this

/-- `sumCellsOk` decides `sumWFOf` where each summand's check decides its clause (`hx`, `hy`). -/
theorem sumCellsOk_wf {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    {cx : {l : USize} → va l → (Fin l.toNat → Bool) → Bool} {cy : {l : USize} → vb l → (Fin l.toNat → Bool) → Bool}
    {wx : va n → (Fin n.toNat → Prop) → Prop} {wy : vb n → (Fin n.toNat → Prop) → Prop}
    (hx : ∀ x (P : Fin n.toNat → Bool) (Q : Fin n.toNat → Prop), (∀ i, Q i ↔ P i = true) → cx x P = true → wx x Q)
    (hy : ∀ y (P : Fin n.toNat → Bool) (Q : Fin n.toNat → Prop), (∀ i, Q i ↔ P i = true) → cy y P = true → wy y Q)
    {P : Fin n.toNat → Bool} {Q : Fin n.toNat → Prop} (hQ : ∀ i, Q i ↔ P i = true) :
    (v : SV va vb n bd) → sumCellsOk cx cy P v = true → sumWFOf wx wy Q v
  | .opt _ x, h => by
    simp only [sumCellsOk, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Option.isNone_iff_eq_none] at h
    simp only [sumWFOf]
    exact fun i hq => (h i).resolve_left (by rwa [hQ i] at hq)
  | .gen _ tag x y, h => by
    simp only [sumWFOf]
    simp only [sumCellsOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨ht, hx'⟩, hy'⟩ := h
    exact ⟨fun i hq => (ht i).resolve_left (by rwa [hQ i] at hq),
      hx x _ _ (fun i => by rw [hQ i]; simp) hx', hy y _ _ (fun i => by rw [hQ i]; simp) hy'⟩

mutual
/-- **`ValsB.cellsOkOn` decides `ValsB.WFOn`** over the rows `Q` that `P` holds, in the direction a literal needs. -/
theorem ValsB.cellsOkOn_wf : {o : Bool} → {A : Obj} → {n : USize} → (x : ValsB o A n) → {P : Fin n.toNat → Bool} →
    {Q : Fin n.toNat → Prop} → (∀ i, Q i ↔ P i = true) → ValsB.cellsOkOn x P = true → ValsB.WFOn x Q
  | _, .atom _, _, x, _, _, hQ, h => ColB.ownedOk_on x hQ h
  | _, .one, _, _, _, _, _, _ => trivial
  | _, .fix _, _, ⟨m, lo, hi, d, f⟩, P, Q, hQ, h => by
    simp only [ValsB.cellsOkOn, cellsBoundsOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Option.isNone_iff_eq_none, cellsLayoutOk] at h
    obtain ⟨⟨⟨⟨⟨⟨hl, hh⟩, hc⟩, ht⟩, hd⟩, hf⟩, hv1, hv2⟩ := h
    exact ⟨ColB.ownedOk_on lo hQ hl, ColB.ownedOk_on hi hQ hh,
      fun i hq => (hc i).resolve_left (by simp [(hQ i).1 hq]),
      Lang.PF.cellsOkOn_wf f (fun _ => iff_of_true trivial rfl) hf, fun i hq => cellTreeBad_none ht i ((hQ i).1 hq),
      fun i hq => cellDepthBad_none hd i ((hQ i).1 hq), Verify.foROk_iff.1 hv1, Verify.foROk_iff.1 hv2⟩
  | _, .prod _ _, _, x, _, _, hQ, h => by
    simp only [ValsB.cellsOkOn, Bool.and_eq_true] at h
    exact ⟨ValsB.cellsOkOn_wf x.1 hQ h.1, ValsB.cellsOkOn_wf x.2 hQ h.2⟩
  | _, .arr _, _, ⟨m, lo, hi, f⟩, P, Q, hQ, h => by
    simp only [ValsB.cellsOkOn, cellsBoundsOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, cellsLayoutOk] at h
    obtain ⟨⟨⟨⟨hl, hh⟩, hc⟩, hf⟩, hv1, hv2⟩ := h
    exact ⟨ColB.ownedOk_on lo hQ hl, ColB.ownedOk_on hi hQ hh,
      fun i hq => (hc i).resolve_left (by simp [(hQ i).1 hq]),
      ValsB.cellsOkOn_wf f (fun _ => iff_of_true trivial rfl) hf, Verify.foROk_iff.1 hv1, Verify.foROk_iff.1 hv2⟩
  | _, .set _, _, ⟨m, lo, hi, f⟩, P, Q, hQ, h | _, .bag _, _, ⟨m, lo, hi, f⟩, P, Q, hQ, h
  | _, .nonEmpty _, _, ⟨m, lo, hi, f⟩, P, Q, hQ, h | _, .vec _ _, _, ⟨m, lo, hi, f⟩, P, Q, hQ, h => by
    simp only [ValsB.cellsOkOn, cellsBoundsOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, cellsLayoutOk] at h
    obtain ⟨⟨⟨⟨⟨hl, hh⟩, hc⟩, hf⟩, ha⟩, hv1, hv2⟩ := h
    exact ⟨ColB.ownedOk_on lo hQ hl, ColB.ownedOk_on hi hQ hh,
      fun i hq => (hc i).resolve_left (by simp [(hQ i).1 hq]),
      ValsB.cellsOkOn_wf f (fun _ => iff_of_true trivial rfl) hf,
      fun i hq => (ha i).resolve_left (by simp [(hQ i).1 hq]), Verify.foROk_iff.1 hv1, Verify.foROk_iff.1 hv2⟩
  | _, .sum _ _, _, s, _, _, hQ, h => by
    simp only [ValsB.cellsOkOn] at h; simp only [ValsB.WFOn]
    exact sumCellsOk_wf (fun x _ _ hQ h => ValsB.cellsOkOn_wf x hQ h) (fun y _ _ hQ h => ValsB.cellsOkOn_wf y hQ h)
      hQ _ h
/-- `Lang.PF.cellsOkOn` decides `Lang.PF.WFOn`: `ValsB.cellsOkOn_wf` over the columns of `F`'s shape rows. -/
theorem Lang.PF.cellsOkOn_wf : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (x : Lang.PF.Cols o F n) →
    {P : Fin n.toNat → Bool} → {Q : Fin n.toNat → Prop} → (∀ i, Q i ↔ P i = true) → Lang.PF.cellsOkOn x P = true →
    Lang.PF.WFOn x Q
  | _, _, .one, _, _, _, _, _, _ => trivial
  | _, _, .X _, _, _, _, _, _, _ => trivial
  | _, _, .const _, _, x, _, _, hQ, h => ValsB.cellsOkOn_wf x hQ h
  | _, _, .prod _ _ _, _, x, _, _, hQ, h => by
    simp only [Lang.PF.cellsOkOn, Bool.and_eq_true] at h
    exact ⟨Lang.PF.cellsOkOn_wf x.1 hQ h.1, Lang.PF.cellsOkOn_wf x.2 hQ h.2⟩
  | _, _, .sum _ _ _, _, s, _, _, hQ, h => by
    simp only [Lang.PF.cellsOkOn] at h; simp only [Lang.PF.WFOn]
    exact sumCellsOk_wf (fun x _ _ hQ h => Lang.PF.cellsOkOn_wf x hQ h)
      (fun y _ _ hQ h => Lang.PF.cellsOkOn_wf y hQ h) hQ _ h
end

/-- **`ValsB.cellsOk` decides `Vals.WF`** in the direction a literal needs. -/
theorem Vals.cellsOk_wf {A : Obj} {n : USize} {x : Vals A n} (h : ValsB.cellsOk x = true) : Vals.WF x :=
  ValsB.cellsOkOn_wf x (fun _ => iff_of_true trivial rfl) h

/-- **`Vals.nub` keeps `Vals.WF`**: its rows are `ValsB.gather`ed from `x`. -/
theorem Vals.nub_wf {A : Obj} {n : USize} {x : Vals A n} {r : (m : USize) × Vals A m} (h : Vals.nub x = .ok r)
    (hx : Vals.WF x) : Vals.WF r.2 := by
  obtain ⟨_, _, _, _, y, _, _, hy, rfl, _⟩ := Vals.nub_ok h
  exact Vals.gather_wf hy hx

/-- **`Tab.canon` keeps `Tab.WF`** (`Vals.nub_wf` of the pair side). -/
theorem Tab.canon_wf {k v : Obj} {R t : Tab k v} (h : R.canon = .ok t) (hR : Tab.WF R) : Tab.WF t := by
  unfold Tab.canon at h
  cases hn : Vals.nub (A := .prod k v) (R.key, R.val) with
  | error e => simp [hn, Functor.map, Except.map] at h
  | ok y => simp only [hn, Functor.map, Except.map, Except.ok.injEq] at h; subst h; exact Vals.nub_wf hn hR

/-- **`ValsB.view` reads back the view a writer put back** (`SV.cols`). -/
@[simp] theorem ValsB.view_cols {o : Bool} {a b : Obj} {n : USize} :
    (v : SumV a b n) → ValsB.view (o := o) (a := a) (b := b) (SV.cols v) = v
  | .opt h x => ValsB.view_ofOpt h x
  | .gen h tag x y => ValsB.view_ofGen h tag x y

/-- `scView` reads back the view a writer put back (`SV.cols`). -/
@[simp] theorem scView_cols {va vb : USize → Type} {n : USize} {bd : Option QAtomicType} :
    (v : SV va vb n bd) → scView bd (SV.cols v) = v
  | .opt h _ => by subst h; rfl
  | .gen h _ _ _ => by subst h; rfl

/-- `catCells` that returned: the joined payload count, the payload `cat` built at it, and `lo`, `hi` each the first
side's column then the second's shifted past the first payload. -/
theorem catCells_ok {o : Bool} {n₁ n₂ : USize} {β : USize → Type} {n m₁ m₂ : USize} {lo₁ hi₁ : ColB o .i64 n₁}
    {lo₂ hi₂ : ColB o .i64 n₂} {cat : (p : USize) → Except String (β p)} {p : USize} {lo hi : ColB o .i64 n} {b : β p}
    (h : catCells n m₁ m₂ lo₁ hi₁ lo₂ hi₂ cat = .ok ⟨p, lo, hi, b⟩) :
    m₁.toNat + m₂.toNat < 2 ^ 63 ∧ p.toNat = m₁.toNat + m₂.toNat ∧ cat p = .ok b ∧ ∃ L₂ H₂,
      ColB.shift m₁.toUInt64 lo₂ = .ok L₂ ∧ ColB.concat n lo₁ L₂ = .ok lo ∧ ColB.shift m₁.toUInt64 hi₂ = .ok H₂ ∧
      ColB.concat n hi₁ H₂ = .ok hi := by
  unfold catCells at h
  by_cases hs : m₁.toNat + m₂.toNat < 2 ^ 63
  · rw [if_pos hs] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i p' hp
    split at h; · cases h
    rename_i L₂ hL₂
    split at h; · cases h
    rename_i lo' hlo
    split at h; · cases h
    rename_i H₂ hH₂
    split at h; · cases h
    rename_i hi' hhi
    split at h; · cases h
    rename_i F hF
    cases h
    exact ⟨hs, catRows_ok hp, hF, L₂, H₂, hL₂, hlo, hH₂, hhi⟩
  · rw [if_neg hs] at h; cases h

/-- **The cells of `catCells`** over the rows each side owns: the cell clause of `ValsB.WFOn` at the joined payload,
and an owned cell's slice of the joined payload rows `R` (the first payload's `R₁`, then the second's `R₂`) is the
slice of its own side. -/
theorem catCells_cells {o : Bool} {n₁ n₂ n m₁ m₂ p : USize} (hn : n.toNat = n₁.toNat + n₂.toNat)
    (hs : m₁.toNat + m₂.toNat < 2 ^ 63) (hpn : p.toNat = m₁.toNat + m₂.toNat) {lo₁ hi₁ : ColB o .i64 n₁}
    {lo₂ hi₂ L₂ H₂ : ColB o .i64 n₂} {lo hi : ColB o .i64 n} (hL₂ : ColB.shift m₁.toUInt64 lo₂ = .ok L₂)
    (hlo : ColB.concat n lo₁ L₂ = .ok lo) (hH₂ : ColB.shift m₁.toUInt64 hi₂ = .ok H₂)
    (hhi : ColB.concat n hi₁ H₂ = .ok hi) {P₁ : Fin n₁.toNat → Prop} {P₂ : Fin n₂.toNat → Prop}
    (hl₁ : ColB.OwnedOn lo₁ P₁) (hh₁ : ColB.OwnedOn hi₁ P₁)
    (hb₁ : ∀ i, P₁ i → 0 ≤ (ColB.get lo₁ i).toInt ∧ (ColB.get lo₁ i).toInt ≤ (ColB.get hi₁ i).toInt ∧
      (ColB.get hi₁ i).toInt ≤ (m₁.toNat : Int))
    (hl₂ : ColB.OwnedOn lo₂ P₂) (hh₂ : ColB.OwnedOn hi₂ P₂)
    (hb₂ : ∀ i, P₂ i → 0 ≤ (ColB.get lo₂ i).toInt ∧ (ColB.get lo₂ i).toInt ≤ (ColB.get hi₂ i).toInt ∧
      (ColB.get hi₂ i).toInt ≤ (m₂.toNat : Int)) :
    ColB.OwnedOn lo (fun c => if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) ∧
    ColB.OwnedOn hi (fun c => if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) ∧
    (∀ c : Fin n.toNat, (if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) →
      0 ≤ (ColB.get lo c).toInt ∧ (ColB.get lo c).toInt ≤ (ColB.get hi c).toInt ∧
        (ColB.get hi c).toInt ≤ (p.toNat : Int)) ∧
    ∀ {α : Type} (R : Fin p.toNat → α) (R₁ : Fin m₁.toNat → α) (R₂ : Fin m₂.toNat → α),
      (∀ j : Fin p.toNat, R j = if hj : j.1 < m₁.toNat then R₁ ⟨j.1, hj⟩ else
        R₂ ⟨j.1 - m₁.toNat, by have := j.2; omega⟩) →
      ∀ c : Fin n.toNat, (if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) →
        sliceRows lo hi c R = if hc : c.1 < n₁.toNat then sliceRows lo₁ hi₁ ⟨c.1, hc⟩ R₁ else
          sliceRows lo₂ hi₂ ⟨c.1 - n₁.toNat, by omega⟩ R₂ := by
  have hU : ∀ m : USize, m.toUInt64.toNat = m.toNat := fun m => by
    have := m.toNat_lt_size; have := USize.size_le; simp
  refine ⟨ColB.concat_wf hn hlo hl₁ (ColB.shift_owned hL₂ hl₂ fun i hp => ?_),
    ColB.concat_wf hn hhi hh₁ (ColB.shift_owned hH₂ hh₂ fun i hp => ?_), fun c hP => ?_, fun R R₁ R₂ hrow c hP => ?_⟩
  · have := hb₂ i hp; exact ⟨by omega, by rw [hU]; omega⟩
  · have := hb₂ i hp; exact ⟨by omega, by rw [hU]; omega⟩
  · rw [ColB.concat_get hn hlo c, ColB.concat_get hn hhi c]
    split
    · rename_i hc
      have := hb₁ ⟨c.1, hc⟩ (by simpa only [dif_pos hc] using hP)
      omega
    · rename_i hc
      have hc' : c.1 - n₁.toNat < n₂.toNat := by omega
      have hp₂ : P₂ ⟨_, hc'⟩ := by simpa only [dif_neg hc] using hP
      have := hb₂ _ hp₂
      have l2 := ColB.shift_get hL₂ hl₂ ⟨_, hc'⟩ hp₂ (by omega) (by rw [hU]; omega)
      have h2 := ColB.shift_get hH₂ hh₂ ⟨_, hc'⟩ hp₂ (by omega) (by rw [hU]; omega)
      rw [hU] at l2 h2
      rw [l2, h2]; omega
  have gl := ColB.concat_get hn hlo c
  have gh := ColB.concat_get hn hhi c
  simp only [sliceRows]
  rw [filterMap_finRange_add hpn]
  split
  · rename_i hc
    have := hb₁ ⟨c.1, hc⟩ (by simpa only [dif_pos hc] using hP)
    rw [dif_pos hc] at gl gh
    rw [List.filterMap_eq_nil_iff (l := List.finRange m₂.toNat) |>.2 fun j _ => by
        rw [if_neg]; rw [gh]; dsimp only; omega, List.append_nil]
    congr 1; funext j
    rw [hrow, dif_pos j.2, gl, gh]
  · rename_i hc
    have hc' : c.1 - n₁.toNat < n₂.toNat := by omega
    have hp₂ : P₂ ⟨_, hc'⟩ := by simpa only [dif_neg hc] using hP
    have := hb₂ _ hp₂
    have l2 := ColB.shift_get hL₂ hl₂ ⟨_, hc'⟩ hp₂ (by omega) (by rw [hU]; omega)
    have h2 := ColB.shift_get hH₂ hh₂ ⟨_, hc'⟩ hp₂ (by omega) (by rw [hU]; omega)
    rw [dif_neg hc] at gl gh
    rw [hU] at l2 h2
    rw [List.filterMap_eq_nil_iff (l := List.finRange m₁.toNat) |>.2 fun j _ => by
        rw [if_neg]; rw [gl, l2]; have := j.2; dsimp only; omega,
      List.nil_append]
    congr 1; funext j
    rw [hrow, dif_neg (by dsimp only; omega), gl, gh, l2, h2]
    have hj : (⟨m₁.toNat + j.1 - m₁.toNat, by omega⟩ : Fin m₂.toNat) = j := Fin.ext (by simp)
    rw [hj]
    by_cases hA : (ColB.get lo₂ ⟨_, hc'⟩).toInt ≤ (j.1 : Int) ∧ (j.1 : Int) < (ColB.get hi₂ ⟨_, hc'⟩).toInt
    · rw [if_pos hA, if_pos (by dsimp only; omega)]
    · rw [if_neg hA, if_neg (by dsimp only; omega)]

/-- A span payload (`Vals.isSpan`) is `WFOn` every row: an owned `i64` column. -/
theorem Vals.isSpan_wf {b : Obj} {p : USize} {F : Vals b p} (h : Vals.isSpan F = true) {Q : Fin p.toNat → Prop} :
    ValsB.WFOn F Q := by
  cases b with
  | atom t => exact trivial
  | _ => simp only [Vals.isSpan, Bool.false_eq_true] at h

/-- **`cellsCat`'s cells are the two sides' cells** (`catCells_cells`), at two span payloads too: there the joined payload
is positions again and `lo`, `hi` join unshifted, so a cell reads the values it read in its own side. The payload is
`ValsB.concat`'s (`hrow` reads it) or a span. -/
theorem cellsCat_cells {o : Bool} {b : Obj} {n₁ n₂ n m₁ m₂ p : USize} (hn : n.toNat = n₁.toNat + n₂.toNat)
    {lo₁ hi₁ : ColB o .i64 n₁} {lo₂ hi₂ : ColB o .i64 n₂} {f₁ : Vals b m₁} {f₂ : Vals b m₂} {lo hi : ColB o .i64 n}
    {F : Vals b p} (h : cellsCat n m₁ m₂ lo₁ hi₁ lo₂ hi₂ f₁ f₂ (fun p => ValsB.concat p f₁ f₂) = .ok ⟨p, lo, hi, F⟩)
    {P₁ : Fin n₁.toNat → Prop} {P₂ : Fin n₂.toNat → Prop}
    (hl₁ : ColB.OwnedOn lo₁ P₁) (hh₁ : ColB.OwnedOn hi₁ P₁)
    (hb₁ : ∀ i, P₁ i → 0 ≤ (ColB.get lo₁ i).toInt ∧ (ColB.get lo₁ i).toInt ≤ (ColB.get hi₁ i).toInt ∧
      (ColB.get hi₁ i).toInt ≤ (m₁.toNat : Int))
    (hl₂ : ColB.OwnedOn lo₂ P₂) (hh₂ : ColB.OwnedOn hi₂ P₂)
    (hb₂ : ∀ i, P₂ i → 0 ≤ (ColB.get lo₂ i).toInt ∧ (ColB.get lo₂ i).toInt ≤ (ColB.get hi₂ i).toInt ∧
      (ColB.get hi₂ i).toInt ≤ (m₂.toNat : Int))
    (hrow : (hp : p.toNat = m₁.toNat + m₂.toNat) → ValsB.concat p f₁ f₂ = .ok F → ∀ j : Fin p.toNat, ValsB.row F j =
      if hj : j.1 < m₁.toNat then ValsB.row f₁ ⟨j.1, hj⟩ else ValsB.row f₂ ⟨j.1 - m₁.toNat, by have := j.2; omega⟩) :
    ColB.OwnedOn lo (fun c => if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) ∧
    ColB.OwnedOn hi (fun c => if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) ∧
    (∀ c : Fin n.toNat, (if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) →
      0 ≤ (ColB.get lo c).toInt ∧ (ColB.get lo c).toInt ≤ (ColB.get hi c).toInt ∧
        (ColB.get hi c).toInt ≤ (p.toNat : Int)) ∧
    (∀ c : Fin n.toNat, (if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) →
      sliceRows lo hi c (ValsB.row F) = if hc : c.1 < n₁.toNat then sliceRows lo₁ hi₁ ⟨c.1, hc⟩ (ValsB.row f₁) else
        sliceRows lo₂ hi₂ ⟨c.1 - n₁.toNat, by omega⟩ (ValsB.row f₂)) ∧
    ((p.toNat = m₁.toNat + m₂.toNat ∧ ValsB.concat p f₁ f₂ = .ok F) ∨ Vals.isSpan F = true) ∧
    Enc.Valid n (ColB.enc lo) ∧ Enc.Valid n (ColB.enc hi) := by
  unfold cellsCat at h
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
    obtain ⟨⟨⟨rfl, h₁⟩, h₂⟩, h63⟩ := hs
    cases b with
    | atom t =>
      cases t
      all_goals try (simp only [Vals.isSpan, Bool.false_eq_true] at h₁; done)
      simp only [Vals.isSpan, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
      simp only [Vals.pos?, Arr.pos, bind, Except.bind, pure, Except.pure] at h
      split at h; · cases h
      rename_i p' hp
      split at h; · cases h
      rename_i lo' hlo
      split at h; · cases h
      rename_i hi' hhi
      cases h
      have hpn := catRows_ok hp
      have e₁ := Arr.pos_of_isPos h₁.1; have e₂ := Arr.pos_of_isPos h₂.1
      have hP : ∀ c : Fin n.toNat, (if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) →
          0 ≤ (ColB.get lo c).toInt ∧ (ColB.get lo c).toInt ≤ (ColB.get hi c).toInt ∧
            (ColB.get hi c).toInt ≤ (p.toNat : Int) := fun c hc => by
        rw [ColB.concat_get hn hlo c, ColB.concat_get hn hhi c]
        split
        · have := hb₁ _ (by rwa [dif_pos ‹_›] at hc); omega
        · have := hb₂ _ (by rwa [dif_neg ‹_›] at hc); omega
      have cl := ColB.concat_wf hn hlo hl₁ hl₂; have ch := ColB.concat_wf hn hhi hh₁ hh₂
      refine ⟨cl, ch, hP, fun c hc => ?_, .inr ?_, ColB.valid_concat hlo, ColB.valid_concat hhi⟩
      swap; · simp only [Vals.isSpan, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨rfl, by omega⟩
      have hlc := ColB.concat_get hn hlo c; have hhc := ColB.concat_get hn hhi c
      rw [sliceRows_pos rfl (ColB.flag_of_owned lo cl c hc) (ColB.flag_of_owned hi ch c hc) (hP c hc)]
      split
      · rename_i h1
        rw [dif_pos h1] at hlc hhc hc
        rw [sliceRows_pos h₁.1 (ColB.flag_of_owned lo₁ hl₁ _ hc) (ColB.flag_of_owned hi₁ hh₁ _ hc) (hb₁ _ hc), hlc, hhc]
      · rename_i h1
        rw [dif_neg h1] at hlc hhc hc
        rw [sliceRows_pos h₂.1 (ColB.flag_of_owned lo₂ hl₂ _ hc) (ColB.flag_of_owned hi₂ hh₂ _ hc) (hb₂ _ hc), hlc, hhc]
    | _ => simp only [Vals.isSpan, Bool.false_eq_true] at h₁
  · obtain ⟨hs, hpn, hF, L₂, H₂, hL₂, hlo, hH₂, hhi⟩ := catCells_ok h
    obtain ⟨cl, ch, cb, cs⟩ := catCells_cells hn hs hpn hL₂ hlo hH₂ hhi hl₁ hh₁ hb₁ hl₂ hh₂ hb₂
    exact ⟨cl, ch, cb, cs _ _ _ (hrow hpn hF), .inl ⟨hpn, hF⟩, ColB.valid_concat hlo, ColB.valid_concat hhi⟩

/-- **Row `c` of a joined sum side** (`sumCatOf`), from the views of the two: the summands' rows join as `hx`, `hy`
say, the band as `Opt.concat_get`, and the tag as `Arr.concat_get`. -/
theorem sumCatOf_row {va vb : USize → Type} {α β : Type} {n₁ n₂ n : USize} {bd : Option QAtomicType}
    (hn : n.toNat = n₁.toNat + n₂.toNat) (optEl : {t : QAtomicType} → bd = some t → Option (El t) → Sum α β)
    {ra : {l : USize} → va l → Fin l.toNat → α} {rb : {l : USize} → vb l → Fin l.toNat → β}
    {wx : {l : USize} → va l → (Fin l.toNat → Prop) → Prop} {wy : {l : USize} → vb l → (Fin l.toNat → Prop) → Prop}
    {cx : va n₁ → va n₂ → Except String (va n)} {cy : vb n₁ → vb n₂ → Except String (vb n)}
    (hx : ∀ x₁ x₂ z, cx x₁ x₂ = .ok z → ∀ (P₁ : Fin n₁.toNat → Prop) (P₂ : Fin n₂.toNat → Prop), wx x₁ P₁ →
      wx x₂ P₂ → ∀ c : Fin n.toNat, (if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) →
        ra z c = if hc : c.1 < n₁.toNat then ra x₁ ⟨c.1, hc⟩ else ra x₂ ⟨c.1 - n₁.toNat, by omega⟩)
    (hy : ∀ y₁ y₂ z, cy y₁ y₂ = .ok z → ∀ (P₁ : Fin n₁.toNat → Prop) (P₂ : Fin n₂.toNat → Prop), wy y₁ P₁ →
      wy y₂ P₂ → ∀ c : Fin n.toNat, (if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) →
        rb z c = if hc : c.1 < n₁.toNat then rb y₁ ⟨c.1, hc⟩ else rb y₂ ⟨c.1 - n₁.toNat, by omega⟩)
    {view : SumCols va vb n bd → SV va vb n bd} (hview : ∀ v, view (SV.cols v) = v)
    (v₁ : SV va vb n₁ bd) (v₂ : SV va vb n₂ bd) {z : SumCols va vb n bd} (h : sumCatOf n cx cy v₁ v₂ = .ok z)
    {P₁ : Fin n₁.toNat → Prop} {P₂ : Fin n₂.toNat → Prop} (h₁ : sumWFOf wx wy P₁ v₁) (h₂ : sumWFOf wx wy P₂ v₂)
    (c : Fin n.toNat) (hP : if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) :
    sumRowOf optEl ra rb c (view z) = if hc : c.1 < n₁.toNat then sumRowOf optEl ra rb ⟨c.1, hc⟩ v₁ else
      sumRowOf optEl ra rb ⟨c.1 - n₁.toNat, by omega⟩ v₂ := by
  rcases v₁ with ⟨hb₁, x₁⟩ | ⟨hb₁, tag₁, x₁, y₁⟩ <;>
    rcases v₂ with ⟨hb₂, x₂⟩ | ⟨hb₂, tag₂, x₂, y₂⟩ <;> simp only [sumCatOf] at h
  · obtain rfl := Option.some.inj (hb₂.symm.trans hb₁)
    simp only [Functor.map, Except.map] at h
    split at h; · cases h
    rename_i w hw
    cases h
    simp only [hview, sumRowOf, Opt.concat_get hn hw c]
    split <;> rfl
  · exact absurd (hb₁.symm.trans hb₂) nofun
  · exact absurd (hb₂.symm.trans hb₁) nofun
  simp only [sumWFOf] at h₁ h₂
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i tag htag
  split at h; · cases h
  rename_i X hX
  split at h; · cases h
  rename_i Y hY
  cases h
  obtain ⟨-, hx₁, hy₁⟩ := h₁
  obtain ⟨-, hx₂, hy₂⟩ := h₂
  have gt := Arr.concat_get hn htag c
  have ex := hx x₁ x₂ X hX _ _ hx₁ hx₂ c
  have ey := hy y₁ y₂ Y hY _ _ hy₁ hy₂ c
  by_cases hc : c.1 < n₁.toNat
  · simp only [dif_pos hc] at gt ex ey hP
    cases ht : tag₁.get ⟨c.1, hc⟩
    · simp only [hview, sumRowOf, dif_pos hc, gt, ht, ex ⟨hP, ht⟩, Bool.false_eq_true, if_false]
    · simp only [hview, sumRowOf, dif_pos hc, gt, ht, ey ⟨hP, ht⟩, if_true]
  · simp only [dif_neg hc] at gt ex ey hP
    cases ht : tag₂.get ⟨c.1 - n₁.toNat, by omega⟩
    · simp only [hview, sumRowOf, dif_neg hc, gt, ht, ex ⟨hP, ht⟩, Bool.false_eq_true, if_false]
    · simp only [hview, sumRowOf, dif_neg hc, gt, ht, ey ⟨hP, ht⟩, if_true]

/-- **A joined sum side owns the rows each side owns** (`sumCatOf`), from the views of the two: the summands' clauses
join as `hx`, `hy` say, at the rows the joined tag gives each. -/
theorem sumCatOf_wf {va vb : USize → Type} {n₁ n₂ n : USize} {bd : Option QAtomicType}
    (hn : n.toNat = n₁.toNat + n₂.toNat)
    {wx : {l : USize} → va l → (Fin l.toNat → Prop) → Prop} {wy : {l : USize} → vb l → (Fin l.toNat → Prop) → Prop}
    {cx : va n₁ → va n₂ → Except String (va n)} {cy : vb n₁ → vb n₂ → Except String (vb n)}
    (hx : ∀ x₁ x₂ z, cx x₁ x₂ = .ok z → ∀ (P₁ : Fin n₁.toNat → Prop) (P₂ : Fin n₂.toNat → Prop), wx x₁ P₁ →
      wx x₂ P₂ → ∀ Q : Fin n.toNat → Prop,
        (∀ c, Q c ↔ if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) → wx z Q)
    (hy : ∀ y₁ y₂ z, cy y₁ y₂ = .ok z → ∀ (P₁ : Fin n₁.toNat → Prop) (P₂ : Fin n₂.toNat → Prop), wy y₁ P₁ →
      wy y₂ P₂ → ∀ Q : Fin n.toNat → Prop,
        (∀ c, Q c ↔ if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) → wy z Q)
    {view : SumCols va vb n bd → SV va vb n bd} (hview : ∀ v, view (SV.cols v) = v)
    (v₁ : SV va vb n₁ bd) (v₂ : SV va vb n₂ bd) {z : SumCols va vb n bd} (h : sumCatOf n cx cy v₁ v₂ = .ok z)
    {P₁ : Fin n₁.toNat → Prop} {P₂ : Fin n₂.toNat → Prop} (h₁ : sumWFOf wx wy P₁ v₁) (h₂ : sumWFOf wx wy P₂ v₂) :
    sumWFOf wx wy (fun c => if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩)
      (view z) := by
  rcases v₁ with ⟨hb₁, x₁⟩ | ⟨hb₁, tag₁, x₁, y₁⟩ <;>
    rcases v₂ with ⟨hb₂, x₂⟩ | ⟨hb₂, tag₂, x₂, y₂⟩ <;> simp only [sumCatOf] at h
  · obtain rfl := Option.some.inj (hb₂.symm.trans hb₁)
    simp only [sumWFOf] at h₁ h₂
    simp only [Functor.map, Except.map] at h
    split at h; · cases h
    rename_i w hw
    cases h; simp only [hview, sumWFOf]
    intro c hc
    rw [Opt.concat_get hn hw c]
    by_cases e : c.1 < n₁.toNat
    · simp only [dif_pos e] at hc ⊢; exact h₁ _ hc
    · simp only [dif_neg e] at hc ⊢; exact h₂ _ hc
  · exact absurd (hb₁.symm.trans hb₂) nofun
  · exact absurd (hb₂.symm.trans hb₁) nofun
  simp only [sumWFOf] at h₁ h₂
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i tag htag
  split at h; · cases h
  rename_i X hX
  split at h; · cases h
  rename_i Y hY
  cases h
  simp only [hview, sumWFOf]
  obtain ⟨ht₁, hx₁, hy₁⟩ := h₁
  obtain ⟨ht₂, hx₂, hy₂⟩ := h₂
  -- a summand of the join owns a row where its side does and the joined tag names it (`Arr.concat_get`)
  have key : ∀ (k : Bool) (i : Fin n.toNat), ((if hc : i.1 < n₁.toNat then P₁ ⟨i.1, hc⟩ else
      P₂ ⟨i.1 - n₁.toNat, by omega⟩) ∧ tag.get i = k) ↔ (if hc : i.1 < n₁.toNat then P₁ ⟨i.1, hc⟩ ∧
      tag₁.get ⟨i.1, hc⟩ = k else P₂ ⟨i.1 - n₁.toNat, by omega⟩ ∧ tag₂.get ⟨i.1 - n₁.toNat, by omega⟩ = k) :=
    fun k i => by
      rw [Arr.concat_get hn htag i]
      by_cases hc : i.1 < n₁.toNat
      · simp only [dif_pos hc]
      · simp only [dif_neg hc]
  refine ⟨fun i hi => ?_, hx x₁ x₂ X hX _ _ hx₁ hx₂ _ (key false), hy y₁ y₂ Y hY _ _ hy₁ hy₂ _ (key true)⟩
  rw [Arr.concat_get hn htag i]
  by_cases hc : i.1 < n₁.toNat
  · simp only [dif_pos hc] at hi ⊢; exact ht₁ _ hi
  · simp only [dif_neg hc] at hi ⊢; exact ht₂ _ hi

mutual
/-- **Row `c` of `ValsB.concat`** is row `c` of `x` below `n₁`, row `c - n₁` of `y` from there, at a row the side it
comes from owns (`P₁` of `x`, `P₂` of `y`): an `arr` row reads `lo`, `hi` through the shift, which holds on owned rows. -/
theorem ValsB.concat_row : {o : Bool} → {A : Obj} → {n₁ n₂ n : USize} → (hn : n.toNat = n₁.toNat + n₂.toNat) →
    (x : ValsB o A n₁) → (y : ValsB o A n₂) → {z : ValsB o A n} → ValsB.concat n x y = .ok z →
    {P₁ : Fin n₁.toNat → Prop} → {P₂ : Fin n₂.toNat → Prop} → ValsB.WFOn x P₁ → ValsB.WFOn y P₂ →
      ∀ c : Fin n.toNat, (if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) →
        ValsB.row z c =
          if hc : c.1 < n₁.toNat then ValsB.row x ⟨c.1, hc⟩ else ValsB.row y ⟨c.1 - n₁.toNat, by omega⟩
  | _, .atom _, _, _, _, hn, _, _, _, h, _, _, _, _, c, _ => ColB.concat_get hn h c
  | _, .prod _ _, _, _, _, hn, x, y, _, h, _, _, hx, hy, c, hP => by
    simp only [ValsB.concat, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i z1 h1
    split at h; · cases h
    rename_i z2 h2
    cases h
    show (ValsB.row z1 c, ValsB.row z2 c) = _
    rw [ValsB.concat_row hn x.1 y.1 h1 hx.1 hy.1 c hP, ValsB.concat_row hn x.2 y.2 h2 hx.2 hy.2 c hP]
    split <;> rfl
  | _, .arr _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy, c, hP => by
    obtain ⟨p, lo, hi, F⟩ := z
    simp only [ValsB.concat] at h
    obtain ⟨hl₁, hh₁, hb₁, hf₁, -⟩ := hx
    obtain ⟨hl₂, hh₂, hb₂, hf₂, -⟩ := hy
    exact (cellsCat_cells hn h hl₁ hh₁ hb₁ hl₂ hh₂ hb₂
      fun hpn hF j => ValsB.concat_row hpn f₁ f₂ hF hf₁ hf₂ j (by split <;> trivial)).2.2.2.1 c hP
  | _, .set _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy, c, hP => by
    obtain ⟨p, lo, hi, F⟩ := z
    simp only [ValsB.concat] at h
    obtain ⟨hl₁, hh₁, hb₁, hf₁, -⟩ := hx
    obtain ⟨hl₂, hh₂, hb₂, hf₂, -⟩ := hy
    show Obj.setRd _ (sliceRows lo hi c (ValsB.row F)) = _
    rw [(cellsCat_cells hn h hl₁ hh₁ hb₁ hl₂ hh₂ hb₂
      fun hpn hF j => ValsB.concat_row hpn f₁ f₂ hF hf₁ hf₂ j (by split <;> trivial)).2.2.2.1 c hP]
    split <;> rfl
  | _, .bag _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy, c, hP => by
    obtain ⟨p, lo, hi, F⟩ := z
    simp only [ValsB.concat] at h
    obtain ⟨hl₁, hh₁, hb₁, hf₁, -⟩ := hx
    obtain ⟨hl₂, hh₂, hb₂, hf₂, -⟩ := hy
    show Multiset.ofList (sliceRows lo hi c (ValsB.row F)) = _
    rw [(cellsCat_cells hn h hl₁ hh₁ hb₁ hl₂ hh₂ hb₂
      fun hpn hF j => ValsB.concat_row hpn f₁ f₂ hF hf₁ hf₂ j (by split <;> trivial)).2.2.2.1 c hP]
    split <;> rfl
  | _, .vec k _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy, c, hP => by
    obtain ⟨p, lo, hi, F⟩ := z
    simp only [ValsB.concat] at h
    obtain ⟨hl₁, hh₁, hb₁, hf₁, -⟩ := hx
    obtain ⟨hl₂, hh₂, hb₂, hf₂, -⟩ := hy
    show Obj.vecRd k _ (sliceRows lo hi c (ValsB.row F)) = _
    rw [(cellsCat_cells hn h hl₁ hh₁ hb₁ hl₂ hh₂ hb₂
      fun hpn hF j => ValsB.concat_row hpn f₁ f₂ hF hf₁ hf₂ j (by split <;> trivial)).2.2.2.1 c hP]
    split <;> rfl
  | _, .nonEmpty _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy, c, hP => by
    obtain ⟨p, lo, hi, F⟩ := z
    simp only [ValsB.concat] at h
    obtain ⟨hl₁, hh₁, hb₁, hf₁, -⟩ := hx
    obtain ⟨hl₂, hh₂, hb₂, hf₂, -⟩ := hy
    show Obj.nonEmptyRd _ (sliceRows lo hi c (ValsB.row F)) = _
    rw [(cellsCat_cells hn h hl₁ hh₁ hb₁ hl₂ hh₂ hb₂
      fun hpn hF j => ValsB.concat_row hpn f₁ f₂ hF hf₁ hf₂ j (by split <;> trivial)).2.2.2.1 c hP]
    split <;> rfl
  | _, .fix _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, d₁, f₁⟩, ⟨m₂, lo₂, hi₂, d₂, f₂⟩, z, h, _, P₂, hx, hy, c, hP => by
    obtain ⟨p, lo, hi, d, G⟩ := z
    simp only [ValsB.concat] at h
    obtain ⟨hs, hpn, hG, L₂, H₂, hL₂, hlo, hH₂, hhi⟩ := catCells_ok h
    simp only [bind, Except.bind, pure, Except.pure] at hG
    split at hG; · cases hG
    split at hG; · cases hG
    rename_i G' hG'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hG
    obtain ⟨-, rfl⟩ := hG
    obtain ⟨hl₁, hh₁, hb₁, hf₁, -⟩ := hx
    obtain ⟨hl₂, hh₂, hb₂, hf₂, -⟩ := hy
    show Obj.treeOf _ (sliceRows lo hi c (Lang.PF.row G')) = _
    rw [(catCells_cells hn hs hpn hL₂ hlo hH₂ hhi hl₁ hh₁ hb₁ hl₂ hh₂ hb₂).2.2.2 _ _ _
      (fun j => Lang.PF.concat_row hpn f₁ f₂ hG' hf₁ hf₂ j (by split <;> trivial)) c hP]
    split <;> rfl
  | _, .sum _ _, n₁, _, _, hn, s₁, s₂, _, h, _, _, hx, hy, c, hP => by
    simp only [ValsB.concat] at h; simp only [ValsB.WFOn] at hx hy; simp only [ValsB.row]
    exact sumCatOf_row hn Obj.optEl (fun x₁ x₂ _ h _ _ hx hy c hP => ValsB.concat_row hn x₁ x₂ h hx hy c hP)
      (fun y₁ y₂ _ h _ _ hx hy c hP => ValsB.concat_row hn y₁ y₂ h hx hy c hP) ValsB.view_cols _ _ h hx hy c hP
  | _, .one, _, _, _, _, _, _, _, _, _, _, _, _, c, _ => by split <;> rfl

/-- **Row `c` of `Lang.PF.concat`**: `ValsB.concat_row` over the columns of `F`'s shape rows. -/
theorem Lang.PF.concat_row : {o b : Bool} → {F : Lang.PF Obj b} → {n₁ n₂ n : USize} →
    (hn : n.toNat = n₁.toNat + n₂.toNat) → (x : Lang.PF.Cols o F n₁) → (y : Lang.PF.Cols o F n₂) →
    {z : Lang.PF.Cols o F n} → Lang.PF.concat n x y = .ok z →
    {P₁ : Fin n₁.toNat → Prop} → {P₂ : Fin n₂.toNat → Prop} → Lang.PF.WFOn x P₁ → Lang.PF.WFOn y P₂ →
      ∀ c : Fin n.toNat, (if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩) →
        Lang.PF.row z c =
          if hc : c.1 < n₁.toNat then Lang.PF.row x ⟨c.1, hc⟩ else Lang.PF.row y ⟨c.1 - n₁.toNat, by omega⟩
  | _, _, .one, _, _, _, _, _, _, _, _, _, _, _, _, c, _ => by split <;> rfl
  | _, _, .X _, _, _, _, _, _, _, _, _, _, _, _, _, c, _ => by split <;> rfl
  | _, _, .const _, _, _, _, hn, x, y, _, h, _, _, hx, hy, c, hP => ValsB.concat_row hn x y h hx hy c hP
  | _, _, .prod _ _ _, _, _, _, hn, x, y, _, h, _, _, hx, hy, c, hP => by
    simp only [Lang.PF.concat, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i z1 h1
    split at h; · cases h
    rename_i z2 h2
    cases h
    show (Lang.PF.row z1 c, Lang.PF.row z2 c) = _
    rw [Lang.PF.concat_row hn x.1 y.1 h1 hx.1 hy.1 c hP, Lang.PF.concat_row hn x.2 y.2 h2 hx.2 hy.2 c hP]
    split <;> rfl
  | _, _, .sum _ _ _, n₁, _, _, hn, s₁, s₂, _, h, _, _, hx, hy, c, hP => by
    simp only [Lang.PF.concat] at h; simp only [Lang.PF.WFOn] at hx hy; simp only [Lang.PF.row]
    exact sumCatOf_row hn _ (fun x₁ x₂ _ h _ _ hx hy c hP => Lang.PF.concat_row hn x₁ x₂ h hx hy c hP)
      (fun y₁ y₂ _ h _ _ hx hy c hP => Lang.PF.concat_row hn y₁ y₂ h hx hy c hP) scView_cols _ _ h hx hy c hP
end

mutual
/-- **`ValsB.concat` owns the rows each side owns**, at their positions in the joined side: a cell of `x` stays inside
the first `m₁` payload rows, one of `y` moves past them by `m₁`, inside the `m₁ + m₂` rows of the joined payload. -/
theorem ValsB.concat_wf : {o : Bool} → {A : Obj} → {n₁ n₂ n : USize} → (hn : n.toNat = n₁.toNat + n₂.toNat) →
    {x : ValsB o A n₁} → {y : ValsB o A n₂} → {z : ValsB o A n} → ValsB.concat n x y = .ok z →
    {P₁ : Fin n₁.toNat → Prop} → {P₂ : Fin n₂.toNat → Prop} → ValsB.WFOn x P₁ → ValsB.WFOn y P₂ →
      ValsB.WFOn z fun c => if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩
  | _, .atom _, _, _, _, hn, _, _, _, h, _, _, hx, hy => ColB.concat_wf hn h hx hy
  | _, .one, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, .prod _ _, _, _, _, hn, _, _, _, h, _, _, hx, hy => by
    simp only [ValsB.concat, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i z1 h1
    split at h; · cases h
    rename_i z2 h2
    cases h
    exact ⟨ValsB.concat_wf hn h1 hx.1 hy.1, ValsB.concat_wf hn h2 hx.2 hy.2⟩
  | _, .arr _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy => by
    obtain ⟨p, lo, hi, F⟩ := z
    simp only [ValsB.concat] at h
    obtain ⟨hl₁, hh₁, hb₁, hf₁, -⟩ := hx
    obtain ⟨hl₂, hh₂, hb₂, hf₂, -⟩ := hy
    obtain ⟨cl, ch, cb, -, hF, vl, vh⟩ := cellsCat_cells hn h hl₁ hh₁ hb₁ hl₂ hh₂ hb₂
      fun hpn hF j => ValsB.concat_row hpn f₁ f₂ hF hf₁ hf₂ j (by split <;> trivial)
    exact ⟨cl, ch, cb, (ValsB.WFOn_congr _ fun _ => ⟨fun _ => trivial, fun _ => by split <;> trivial⟩).1
      (hF.elim (fun ⟨hpn, hF⟩ => ValsB.concat_wf hpn hF hf₁ hf₂) fun h => Vals.isSpan_wf h), vl, vh⟩
  | _, .set _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy
  | _, .bag _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy
  | _, .nonEmpty _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy
  | _, .vec _ _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩, z, h, _, P₂, hx, hy => by
    obtain ⟨p, lo, hi, F⟩ := z
    simp only [ValsB.concat] at h
    obtain ⟨hl₁, hh₁, hb₁, hf₁, ha₁, -⟩ := hx
    obtain ⟨hl₂, hh₂, hb₂, hf₂, ha₂, -⟩ := hy
    obtain ⟨cl, ch, cb, cs, hF, vl, vh⟩ := cellsCat_cells hn h hl₁ hh₁ hb₁ hl₂ hh₂ hb₂
      fun hpn hF j => ValsB.concat_row hpn f₁ f₂ hF hf₁ hf₂ j (by split <;> trivial)
    refine ⟨cl, ch, cb, (ValsB.WFOn_congr _ fun _ => ⟨fun _ => trivial, fun _ => by split <;> trivial⟩).1
      (hF.elim (fun ⟨hpn, hF⟩ => ValsB.concat_wf hpn hF hf₁ hf₂) fun h => Vals.isSpan_wf h), fun c hP => ?_, vl, vh⟩
    rw [cs c hP]
    split
    · rename_i hc; exact ha₁ _ (by simpa only [dif_pos hc] using hP)
    · rename_i hc; exact ha₂ _ (by simpa only [dif_neg hc] using hP)
  | _, .fix _, n₁, n₂, _, hn, ⟨m₁, lo₁, hi₁, d₁, f₁⟩, ⟨m₂, lo₂, hi₂, d₂, f₂⟩, z, h, _, P₂, hx, hy => by
    obtain ⟨p, lo, hi, d, G⟩ := z
    simp only [ValsB.concat] at h
    obtain ⟨hs, hpn, hG, L₂, H₂, hL₂, hlo, hH₂, hhi⟩ := catCells_ok h
    simp only [bind, Except.bind, pure, Except.pure] at hG
    split at hG; · cases hG
    rename_i D' hD'
    split at hG; · cases hG
    rename_i G' hG'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hG
    obtain ⟨rfl, rfl⟩ := hG
    obtain ⟨hl₁, hh₁, hb₁, hf₁, ht₁, hd₁, -⟩ := hx
    obtain ⟨hl₂, hh₂, hb₂, hf₂, ht₂, hd₂, -⟩ := hy
    obtain ⟨cl, ch, cb, cs⟩ := catCells_cells hn hs hpn hL₂ hlo hH₂ hhi hl₁ hh₁ hb₁ hl₂ hh₂ hb₂
    have hrow := fun j => Lang.PF.concat_row hpn f₁ f₂ hG' hf₁ hf₂ j (by split <;> trivial)
    have hdj : ∀ j : Fin p.toNat, (fun j => (D'.get j).toInt) j = if hj : j.1 < m₁.toNat then
        (fun j => (d₁.get j).toInt) ⟨j.1, hj⟩ else (fun j => (d₂.get j).toInt) ⟨j.1 - m₁.toNat, by omega⟩ :=
      fun j => by simp only [Arr.concat_get hpn hD' j]; split <;> rfl
    refine ⟨cl, ch, cb, (Lang.PF.WFOn_congr _ fun _ => ⟨fun _ => trivial, fun _ => by split <;> trivial⟩).1
      (Lang.PF.concat_wf hpn hG' hf₁ hf₂), fun c hP => ?_, fun c hP => ?_, ColB.valid_concat hlo, ColB.valid_concat hhi⟩
    · rw [cs _ _ _ hrow c hP]
      split
      · rename_i hc; exact ht₁ _ (by simpa only [dif_pos hc] using hP)
      · rename_i hc; exact ht₂ _ (by simpa only [dif_neg hc] using hP)
    · rw [Lang.PF.rowsImpl_eq, depthBadAt_cell, cs _ _ _ hrow c hP,
      cs (fun j => (D'.get j).toInt) (fun j => (d₁.get j).toInt) (fun j => (d₂.get j).toInt) hdj c hP]
      by_cases hc : c.1 < n₁.toNat
      · have := hd₁ _ (by simpa only [dif_pos hc] using hP)
        rw [Lang.PF.rowsImpl_eq, depthBadAt_cell] at this
        simpa only [dif_pos hc] using this
      · have := hd₂ _ (by simpa only [dif_neg hc] using hP)
        rw [Lang.PF.rowsImpl_eq, depthBadAt_cell] at this
        simpa only [dif_neg hc] using this
  | _, .sum _ _, n₁, n₂, n, hn, s₁, s₂, _, h, P₁, P₂, hx, hy => by
    simp only [ValsB.concat] at h; simp only [ValsB.WFOn] at hx hy ⊢
    exact sumCatOf_wf hn (fun x₁ x₂ _ h _ _ hx hy _ hQ => (ValsB.WFOn_congr _ hQ).2 (ValsB.concat_wf hn h hx hy))
      (fun y₁ y₂ _ h _ _ hx hy _ hQ => (ValsB.WFOn_congr _ hQ).2 (ValsB.concat_wf hn h hx hy)) ValsB.view_cols _ _ h
      hx hy
/-- **`Lang.PF.concat` owns the rows each side owns**: `ValsB.concat_wf` over the columns of `F`'s shape rows. -/
theorem Lang.PF.concat_wf : {o b : Bool} → {F : Lang.PF Obj b} → {n₁ n₂ n : USize} →
    (hn : n.toNat = n₁.toNat + n₂.toNat) → {x : Lang.PF.Cols o F n₁} → {y : Lang.PF.Cols o F n₂} →
    {z : Lang.PF.Cols o F n} → Lang.PF.concat n x y = .ok z →
    {P₁ : Fin n₁.toNat → Prop} → {P₂ : Fin n₂.toNat → Prop} → Lang.PF.WFOn x P₁ → Lang.PF.WFOn y P₂ →
      Lang.PF.WFOn z fun c => if hc : c.1 < n₁.toNat then P₁ ⟨c.1, hc⟩ else P₂ ⟨c.1 - n₁.toNat, by omega⟩
  | _, _, .one, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .X _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _, _, .const _, _, _, _, hn, _, _, _, h, _, _, hx, hy => ValsB.concat_wf hn h hx hy
  | _, _, .prod _ _ _, _, _, _, hn, _, _, _, h, _, _, hx, hy => by
    simp only [Lang.PF.concat, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i z1 h1
    split at h; · cases h
    rename_i z2 h2
    cases h
    exact ⟨Lang.PF.concat_wf hn h1 hx.1 hy.1, Lang.PF.concat_wf hn h2 hx.2 hy.2⟩
  | _, _, .sum _ _ _, n₁, n₂, n, hn, s₁, s₂, _, h, P₁, P₂, hx, hy => by
    simp only [Lang.PF.concat] at h; simp only [Lang.PF.WFOn] at hx hy ⊢
    exact sumCatOf_wf hn
      (fun x₁ x₂ _ h _ _ hx hy _ hQ => (Lang.PF.WFOn_congr _ hQ).2 (Lang.PF.concat_wf hn h hx hy))
      (fun y₁ y₂ _ h _ _ hx hy _ hQ => (Lang.PF.WFOn_congr _ hQ).2 (Lang.PF.concat_wf hn h hx hy)) scView_cols _ _ h
      hx hy
end

/-- **The payload of a `fix F` side's `ValsB.concat` is the concat of the depths and of the shape rows' columns**
`d₁ ++ d₂`, `f₁ ++ f₂` at the summed count `p`; `lo`, `hi` as in `catCells_ok`. -/
theorem ValsB.concat_fix_payload {o : Bool} {F : Lang.PF Obj true} {n₁ n₂ n m₁ m₂ p : USize}
    {lo₁ hi₁ : ColB o .i64 n₁} {lo₂ hi₂ : ColB o .i64 n₂} {d₁ : Arr .i64 m₁} {d₂ : Arr .i64 m₂}
    {f₁ : Lang.PF.Cols false F m₁} {f₂ : Lang.PF.Cols false F m₂} {lo hi : ColB o .i64 n} {d : Arr .i64 p}
    {G : Lang.PF.Cols false F p}
    (h : ValsB.concat (A := .fix F) n ⟨m₁, lo₁, hi₁, d₁, f₁⟩ ⟨m₂, lo₂, hi₂, d₂, f₂⟩ = .ok ⟨p, lo, hi, d, G⟩) :
    Arr.concat p d₁ d₂ = .ok d ∧ Lang.PF.concat p f₁ f₂ = .ok G ∧ p.toNat = m₁.toNat + m₂.toNat ∧
      ∃ L₂ H₂, ColB.shift m₁.toUInt64 lo₂ = .ok L₂ ∧ ColB.concat n lo₁ L₂ = .ok lo ∧
        ColB.shift m₁.toUInt64 hi₂ = .ok H₂ ∧ ColB.concat n hi₁ H₂ = .ok hi := by
  simp only [ValsB.concat] at h
  obtain ⟨-, hpn, hG, L₂, H₂, hL₂, hlo, hH₂, hhi⟩ := catCells_ok h
  simp only [bind, Except.bind, pure, Except.pure] at hG
  split at hG; · cases hG
  rename_i d' hd'
  split at hG; · cases hG
  rename_i G' hG'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hG
  obtain ⟨rfl, rfl⟩ := hG
  exact ⟨hd', hG', hpn, L₂, H₂, hL₂, hlo, hH₂, hhi⟩

/-- **What a successful `Tab.concat` is** (so `Tab.union R S = canon (R.concat S)`): the summed count `catRows`, and
`ValsB.concat` at it of the keys and of the values. -/
theorem Tab.concat_vals {k v : Obj} {R S C : Tab k v} (h : R.concat S = .ok C) :
    catRows R.n S.n = .ok C.n ∧ ValsB.concat C.n R.key S.key = .ok C.key ∧ ValsB.concat C.n R.val S.val = .ok C.val := by
  unfold Tab.concat at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i n hp
  split at h; · cases h
  rename_i K hK
  split at h; · cases h
  rename_i V hV
  cases h
  exact ⟨hp, hK, hV⟩

/-- **`ValsB.concat` keeps `Vals.WF`**: `ValsB.concat_wf` at `P = True`. -/
theorem Vals.concat_wf {A : Obj} {n₁ n₂ n : USize} (hn : n.toNat = n₁.toNat + n₂.toNat) {x : Vals A n₁}
    {y : Vals A n₂} {z : Vals A n} (h : ValsB.concat n x y = .ok z) (hx : Vals.WF x) (hy : Vals.WF y) : Vals.WF z :=
  (ValsB.WFOn_congr z fun _ => ⟨fun _ => trivial, fun _ => by split <;> trivial⟩).1 (ValsB.concat_wf hn h hx hy)

/-- **Column `ez` reads as `ex` then `ey` at the word level**, the second's words plus `s`: at row `c` the flag is `ex`'s
below `n₁` and `ey`'s at `c - n₁` from there, and where it is `0` the `i64` word is that source's word (`ey`'s plus `s`),
cut by `cutBit t`. `s = 0` for an atom column, the payload count `m₁` for the `lo`/`hi` of an `arr` or `fix` side. -/
def Enc.CatRaw (t : QAtomicType) (s : UInt64) (n₁ n₂ n : USize) (ez ex ey : Enc) : Prop :=
  ∀ c : Fin n.toNat, (foRNuls n ez)[c.1]? = (if hc : c.1 < n₁.toNat then (foRNuls n₁ ex)[c.1]?
      else (foRNuls n₂ ey)[c.1 - n₁.toNat]?) ∧
    ((foRNuls n ez)[c.1]? = some 0 → (raw .i64 n ez)[c.1]? = some (cutBit t (if hc : c.1 < n₁.toNat then
      (raw t n₁ ex)[c.1]?.getD 0 else s + (raw t n₂ ey)[c.1 - n₁.toNat]?.getD 0)))

/-- **An atom column's `ColB.concat` is `Enc.CatRaw` at `s = 0`**: `ColB.concat_raw` read through `getD`. -/
theorem ColB.concat_catRaw {o : Bool} {t : QAtomicType} {n₁ n₂ n : USize} {x : ColB o t n₁} {y : ColB o t n₂}
    {z : ColB o t n} (hn : n.toNat = n₁.toNat + n₂.toNat) (h : ColB.concat n x y = .ok z) :
    Enc.CatRaw t 0 n₁ n₂ n (ColB.enc z) (ColB.enc x) (ColB.enc y) := fun c => by
  obtain ⟨f, w⟩ := ColB.concat_raw hn h c
  refine ⟨f, fun h0 => ?_⟩
  rw [w h0]
  by_cases hc : c.1 < n₁.toNat <;> simp [hc]

/-- **The `lo` (or `hi`) column of `catCells` is `Enc.CatRaw` at `s = m₁`**: `ColB.concat` of `x` and the second side's
column shifted by the first payload count `m₁`, so row `c ≥ n₁` reads `m₁` plus the word of row `c - n₁` of the right
side, row `c < n₁` the left side's word. Composes `ColB.shift_raw` with `ColB.concat_raw`. -/
theorem ColB.concat_shift_catRaw {o : Bool} {n₁ n₂ n : USize} {m : UInt64} {x : ColB o .i64 n₁} {y L : ColB o .i64 n₂}
    {z : ColB o .i64 n} (hn : n.toNat = n₁.toNat + n₂.toNat) (hs : ColB.shift m y = .ok L)
    (h : ColB.concat n x L = .ok z) :
    Enc.CatRaw .i64 m n₁ n₂ n (ColB.enc z) (ColB.enc x) (ColB.enc y) := fun c => by
  obtain ⟨f, w⟩ := ColB.concat_raw hn h c
  by_cases hc : c.1 < n₁.toNat
  · simp only [dif_pos hc] at f w ⊢
    exact ⟨f, fun h0 => by rw [w h0]⟩
  · simp only [dif_neg hc] at f w ⊢
    obtain ⟨sf, sw⟩ := ColB.shift_raw hs ⟨c.1 - n₁.toNat, by omega⟩
    refine ⟨f.trans sf, fun h0 => ?_⟩
    have h1 : (foRNuls n₂ (ColB.enc y))[c.1 - n₁.toNat]? = some 0 := sf ▸ f ▸ h0
    rw [w h0]
    simp only [cutBit, if_neg (by decide : QAtomicType.i64 ≠ .u1)]
    rw [sw h1]; rfl

/-- **A `prod` side's `ValsB.concat` concatenates the two components**: the pair of the two joins. -/
theorem ValsB.concat_prod {o : Bool} {a b : Obj} {n₁ n₂ n : USize} {x : ValsB o (.prod a b) n₁}
    {y : ValsB o (.prod a b) n₂} {z : ValsB o (.prod a b) n} (h : ValsB.concat n x y = .ok z) :
    ValsB.concat n x.1 y.1 = .ok z.1 ∧ ValsB.concat n x.2 y.2 = .ok z.2 := by
  simp only [ValsB.concat, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i z1 h1
  split at h; · cases h
  rename_i z2 h2
  cases h
  exact ⟨h1, h2⟩

/-- **A `sum` band side's `ValsB.concat` is `Opt.concat` of the bands**, whose words are `Enc.CatRaw` at `s = 0`
(`ColB.concat_catRaw` at ownership `true`). -/
theorem ValsB.concat_sum_opt {o : Bool} {a b : Obj} {t : QAtomicType} {n₁ n₂ n : USize} {hb : Obj.band a b = some t}
    {s₁ : ValsB o (.sum a b) n₁} {s₂ : ValsB o (.sum a b) n₂} {z : ValsB o (.sum a b) n} {x₁ : Opt t n₁}
    {x₂ : Opt t n₂} (hn : n.toNat = n₁.toNat + n₂.toNat) (h : ValsB.concat n s₁ s₂ = .ok z)
    (h₁ : s₁.view = .opt hb x₁) (h₂ : s₂.view = .opt hb x₂) :
    ∃ w : Opt t n, z.view = .opt hb w ∧ Opt.concat n x₁ x₂ = .ok w ∧
      Enc.CatRaw t 0 n₁ n₂ n w.enc x₁.enc x₂.enc := by
  simp only [ValsB.concat, h₁, h₂, sumCatOf, Functor.map, Except.map] at h
  split at h; · cases h
  rename_i w hw
  cases h
  exact ⟨w, ValsB.view_cols (.opt hb w), hw, ColB.concat_catRaw (o := true) hn hw⟩

/-- **A `sum` side with a tag: `ValsB.concat` concatenates the tags and each summand**, the tag's words
`Enc.CatRaw` at `s = 0`; the joined side reads back as the view of the three joins. -/
theorem ValsB.concat_sum_gen {o : Bool} {a b : Obj} {n₁ n₂ n : USize} {hb : Obj.band a b = none}
    {s₁ : ValsB o (.sum a b) n₁} {s₂ : ValsB o (.sum a b) n₂} {z : ValsB o (.sum a b) n}
    {t₁ : Arr .u1 n₁} {t₂ : Arr .u1 n₂} {x₁ : ValsB true a n₁} {x₂ : ValsB true a n₂} {y₁ : ValsB true b n₁}
    {y₂ : ValsB true b n₂} (hn : n.toNat = n₁.toNat + n₂.toNat) (h : ValsB.concat n s₁ s₂ = .ok z)
    (h₁ : s₁.view = .gen hb t₁ x₁ y₁) (h₂ : s₂.view = .gen hb t₂ x₂ y₂) :
    ∃ (tg : Arr .u1 n) (x : ValsB true a n) (y : ValsB true b n), z.view = .gen hb tg x y ∧
      Arr.concat n t₁ t₂ = .ok tg ∧ ValsB.concat n x₁ x₂ = .ok x ∧ ValsB.concat n y₁ y₂ = .ok y ∧
      Enc.CatRaw .u1 0 n₁ n₂ n tg.enc t₁.enc t₂.enc := by
  simp only [ValsB.concat, h₁, h₂, sumCatOf, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i tg htg
  split at h; · cases h
  rename_i x hx
  split at h; · cases h
  rename_i y hy
  cases h
  exact ⟨tg, x, y, ValsB.view_cols (.gen hb tg x y), htg, hx, hy, ColB.concat_catRaw (o := false) hn htg⟩

/-! ## Checks: CONCAT keeps every stored word -/


end Rel
