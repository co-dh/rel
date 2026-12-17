module

public import Rel.Run.Canon
public import Rel.Run.Tree

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! Column helpers shared by the set operators (`Rel/Run/SetOps.lean`) and composition (`Rel/Run/Comp.lean`), each a
composition of the five kernels on encoded columns: a constant column, a pointwise map, a running fold, and CONCAT
(`doc/finished/rel-kernels.md`) of two tables' columns. Their laws are in `Rel/RepCols.lean`. -/

namespace Rel
open  Rel.Kernel Rel.Verify

/-- The running fold of `op` over the `n` words of `a` from the word `0`: `kscan` with one segment. -/
def colPrefix (op : Op) (n : USize) (a : Enc) : Except String Enc := do
  let z ← colConst n 0
  let r ← kscan op false .i64 .i64 n z [(n, z), (n, a)]
  pure r.1

/-- The count a fold result `v` (`kscan`'s second component) reads as: its word as a signed count, `0` at `n = 0`. -/
def foldCount (v : Option UInt64) : Nat := (v.getD 0).toInt64.toNatClampNeg

/-- `colPrefix` and its last word as a count, from the one `kscan`'s fold result. -/
def colPrefixN (op : Op) (n : USize) (a : Enc) : Except String (Enc × Nat) := do
  let z ← colConst n 0
  let r ← kscan op false .i64 .i64 n z [(n, z), (n, a)]
  pure (r.1, foldCount r.2)

/-- The last word of `colPrefix op n a` as a count, where the column itself is not read again: `kscan` with `ends`, so
no `n`-row column is written. -/
def colTotal (op : Op) (n : USize) (a : Enc) : Except String Nat := do
  let z ← colConst n 0
  pure (foldCount (← kscan op false .i64 .i64 n z [(n, z), (n, a)] [] [] true).2)

/-- The `n` words `i + s`: one `kscan` of the positions with `s` added by its post chain, not `colMap .add` of a
`colConst n s`, which costs a `kscatter` more (`colMap_const_eq`). -/
def shiftCol (n : USize) (s : UInt64) : Except String Enc := colMap .first n .pos .pos .i64 .i64 [] [(.add, s)]

/-- `colMap`'s answer as an `Arr t n`, the map's output well formed at `t` (`colMap_closed`). -/
def colArr (op : Op) (n : USize) (a b : Enc) (t : QAtomicType := .i64) (s : QAtomicType := .i64)
    (pre post : List (Op × UInt64) := []) (hs : kscanStream op [(n, a), (n, b)] pre post = false := by lockstep)
    (hF : op.nulFold = none ∨ ∀ p ∈ [(n, a), (n, b)], hasNul p.2 = false := by nulfree) :
    Except String (Arr t n) :=
  match h : colMap op n a b t s pre post with
  | .ok o => .ok (Arr.mk o (colMap_closed hs h hF).2.1 (colMap_closed hs h hF).2.2)
  | .error s => .error s

/-- The `kscan` chain taking a word of the atom `t` to the word its verbs and orders compute on: an `f32` word widened to
    `f64` (`Op.f32to64`, `fval`); `i64` and `f64` as stored; any other ordered atom to the `i64` word of its value
    (`Op.cast r .i64`, `r` its `ordNum`: `iordAt`); any other as stored. -/
def widen (t : QAtomicType) : List (Op × UInt64) :=
  match t with
  | .f32 => [(.f32to64, 0)]
  | .i64 | .f64 => []
  | t => match t.ordNum with
    | some r => [(.cast r .i64, 0)]
    | none => []

/-- Two columns hold no null: the sources of a lock-step `kscan` over them satisfy `kscan`'s `hF` (an `Arr` is null-free
by its type, `x.plain`, so `max`/`min` of arrays never meets an in-band null). -/
theorem nulFree₂ {n : USize} {a b : Enc} (ha : hasNul a = false) (hb : hasNul b = false) :
    ∀ p ∈ [(n, a), (n, b)], hasNul p.2 = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl)
  · exact ha
  · exact hb

/-- `kscan`'s answer as an `Arr t n`, well formed at `t` (`kscan_closed`). -/
def scanArr (op : Op) (rev : Bool) (s t : QAtomicType) (n : USize) (seg : Option Enc) (es : List (USize × Enc))
    (pre post : List (Op × UInt64) := []) (hs : kscanStream op es pre post = false := by lockstep)
    (hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false := by nulfree) :
    Except String (Arr t n) :=
  match h : kscan op rev s t n seg es pre post with
  | .ok r =>
    let hc := kscan_closed (fun h => absurd h (by rw [hs]; decide)) hF h
    .ok (Arr.mk r.1 hc.2.1 hc.2.2)
  | .error s => .error s

/-- `kscan`'s answer as an `Opt t n`, well formed at `t` whatever nulls its sources hold (`kscan_wf`); `noMin`, so a
non-null row holding the word `2^63` is the writer's error, with no pass over the answer. -/
def scanOpt (op : Op) (rev : Bool) (s t : QAtomicType) (n : USize) (seg : Option Enc) (es : List (USize × Enc))
    (pre post : List (Op × UInt64) := []) : Except String (Opt t n) :=
  match h : kscan op rev s t n seg es pre post false true with
  | .ok r => .ok (Opt.mk r.1 (kscan_wf (kscan_noMin h).1).2 (kscan_noMin h).2)
  | .error s => .error s

/-- **`scanOpt` is the checked `kscan`** on the answer's column; `kscan_noMin` gives the unchecked call. -/
theorem scanOpt_ok {op : Op} {rev : Bool} {s t : QAtomicType} {n : USize} {seg : Option Enc}
    {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {x : Opt t n}
    (h : scanOpt op rev s t n seg es pre post = .ok x) :
    ∃ c, kscan op rev s t n seg es pre post false true = .ok (x.enc, c) := by
  unfold scanOpt at h; split at h
  · rename_i r hk
    cases h; exact ⟨r.2, hk⟩
  · cases h

/-- `scanOpt`'s answer is in the writers' layout (`kscan_wf`). -/
theorem scanOpt_valid {op : Op} {rev : Bool} {s t : QAtomicType} {n : USize} {seg : Option Enc}
    {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {x : Opt t n}
    (h : scanOpt op rev s t n seg es pre post = .ok x) : Kernel.Enc.Valid n x.enc :=
  let ⟨_, hk⟩ := scanOpt_ok h; (kscan_wf (kscan_noMin hk).1).1

/-- `scanArr`'s answer is in the writers' layout (`kscan_wf`). -/
theorem scanArr_valid {op : Op} {rev : Bool} {s t : QAtomicType} {n : USize} {seg : Option Enc}
    {es : List (USize × Enc)} {pre post : List (Op × UInt64)} {hs : kscanStream op es pre post = false}
    {hF : op.nulFold = none ∨ ∀ p ∈ es, hasNul p.2 = false} {x : Arr t n}
    (h : scanArr op rev s t n seg es pre post hs hF = .ok x) : Kernel.Enc.Valid n x.enc := by
  unfold scanArr at h; split at h
  · rename_i r hk; cases h; exact (kscan_wf hk).1
  · cases h

/-- **`colArr` is `colMap`** on the array's column. -/
theorem colArr_ok {op : Op} {n : USize} {a b : Enc} {t s : QAtomicType} {pre post : List (Op × UInt64)}
    {w : Arr t n} {hs : kscanStream op [(n, a), (n, b)] pre post = false}
    {hF : op.nulFold = none ∨ ∀ p ∈ [(n, a), (n, b)], hasNul p.2 = false} (h : colArr op n a b t s pre post hs hF = .ok w) : colMap op n a b t s pre post = .ok w.enc := by
  unfold colArr at h; split at h
  · cases h; rename_i o hc; exact hc
  · cases h

/-- A column's word read at `t` is forbidden only where its 64-bit word is: a narrower width holds smaller words. -/
theorem raw_minWord {t : QAtomicType} {n : USize} {e : Enc} {k : Nat}
    (h : (Enc.raw t n e)[k]?.getD 0 = t.forbidden.toUInt64) : (Enc.raw .i64 n e)[k]? = some t.forbidden.toUInt64 := by
  have hz := t.forbidden_ge
  have hne : (0 : UInt64) ≠ t.forbidden.toUInt64 := by
    intro he; rw [← he] at hz; exact absurd hz (by decide)
  cases e with
  | foR md pk =>
    by_cases hu : t = .u1
    · subst hu
      simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range] at h
      split at h
      · have := congrArg UInt64.toNat h
        simp at this; omega
      · simp [hne] at h
    cases hw : t.width with
    | none => cases t <;> simp [Enc.raw, hw, hne] at h hu
    | some w =>
      rw [raw_foR t w hw hu, Array.getElem?_map, Array.getElem?_range] at h
      rw [raw_foR .i64 8 rfl (by decide), Array.getElem?_map, Array.getElem?_range]
      split at h
      · rename_i hk
        rw [if_pos hk]
        simp only [Option.map_some, Option.getD_some, Option.some.injEq] at h ⊢
        have hN := congrArg UInt64.toNat h
        simp only [UInt64.toNat_ofNat', UInt64.reduceToNat] at hN
        by_cases h8 : 8 * w < 64
        · have h1 := Nat.mod_lt (Column.foRBits md pk (Column.blockStarts md) k).toNat (Nat.two_pow_pos (8 * w))
          have h2 : 2 ^ (8 * w) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
          have h3 := Nat.mod_le ((Column.foRBits md pk (Column.blockStarts md) k).toNat % 2 ^ (8 * w)) (2 ^ 64)
          omega
        · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 64 ≤ 8 * w))] at hN
          apply UInt64.toNat_inj.1
          simpa using hN
      · simp [hne] at h
  | pos =>
    -- `pos` is a column at `i64` only; at every other type `raw` is empty
    cases t <;> try (simp [Enc.raw, hne] at h; done)
    revert h
    cases (Enc.raw .i64 n .pos)[k]? <;> simp [hne]

/-- A stream of two nullable columns holds no non-null forbidden word: each of its rows is a source's row, flag and all. -/
theorem Opt.stream_noMin {t : QAtomicType} {w : Nat} (ht : t.width = some w) {n₁ n₂ n : USize} (x : Opt t n₁)
    (y : Opt t n₂) (hn : n₁.toNat + n₂.toNat = n.toNat) : Enc.NoMin t n (streamEnc t t [(n₁, x.enc), (n₂, y.enc)]) := by
  intro i hi h0 hr
  obtain ⟨md, pk, hE⟩ : ∃ md pk, streamEnc t t [(n₁, x.enc), (n₂, y.enc)] = .foR md pk := ⟨_, _, rfl⟩
  have hW : ∀ p ∈ [(n₁, x.enc), (n₂, y.enc)], Enc.WF t p.1 p.2 := by simp; exact ⟨x.wf, y.wf⟩
  -- a source row that is no null is not forbidden, cut to `t` or not
  have src : ∀ {m : USize} (z : Opt t m) (k : Nat), k < m.toNat → (foRNuls m z.enc)[k]?.getD 0 = 0 →
      cutBit t ((z.enc.raw t m)[k]?.getD 0) ≠ t.forbidden.toUInt64 := by
    intro m z k hk hf hc
    have hs : k < (foRNuls m z.enc).size := by rw [foRNuls_size]; exact hk
    rw [Array.getElem?_eq_getElem hs, Option.getD_some] at hf
    unfold cutBit at hc
    split at hc
    · have hz := t.forbidden_ge
      have := congrArg UInt64.toNat hc
      simp at this; omega
    · exact z.noMin k hk (by rw [Array.getElem?_eq_getElem hs, hf]) (raw_minWord hc)
  have row : ∀ (j k : Nat) (hj : j < 2), k < ([(n₁, x.enc), (n₂, y.enc)][j]'hj).1.toNat →
      (([(n₁, x.enc), (n₂, y.enc)].take j).map (·.1.toNat)).sum + k = i → False := by
    intro j k hj hk hik
    have hne : (foRNuls ([(n₁, x.enc), (n₂, y.enc)][j]'hj).1 ([(n₁, x.enc), (n₂, y.enc)][j]'hj).2)[k]?.getD 0 = 0 →
        cutBit t ((([(n₁, x.enc), (n₂, y.enc)][j]'hj).2.raw t ([(n₁, x.enc), (n₂, y.enc)][j]'hj).1)[k]?.getD 0) ≠
          t.forbidden.toUInt64 := by
      match j, hj with
      | 0, _ => exact src x k hk
      | 1, _ => exact src y k hk
    have hg := kscan_stream_get (s := t) (t := t) (by rw [ht]; rfl) hW (n := n) (by simpa using hn) hj hk hE
      fun hf => .inl (hne hf)
    rw [hik] at hg
    rw [hE] at h0 hr
    simp only [foRNuls, Array.getElem?_map, Array.getElem?_range, hi, if_true, Option.map_some,
      Option.some.injEq] at h0
    rw [raw_foR .i64 8 rfl (by decide), Array.getElem?_map, Array.getElem?_range, if_pos hi, Option.map_some] at hr
    simp only [Option.some.injEq, Nat.reduceMul, ofNat_toNat_mod64] at hr
    have hnul : Column.foRNul md pk (Column.blockStarts md) i = false := by
      revert h0; cases Column.foRNul md pk (Column.blockStarts md) i <;> decide
    simp only [Column.foROpt, hnul, Bool.false_eq_true, if_false] at hg
    split at hg
    · cases hg
    · rename_i hf
      exact hne (by simpa using hf) ((Option.some.inj hg).symm.trans hr)
  by_cases h1 : i < n₁.toNat
  · exact row 0 i (by decide) h1 (by simp)
  · exact row 1 (i - n₁.toNat) (by decide) (show _ < n₂.toNat by omega) (by simp; omega)

/-- **CONCAT of two nullable columns of one type**: ONE `kscan` stream of `x` then `y` (`kscanStream`, `.first` with no
chain), which re-encodes the `n₁ + n₂` words block by block and carries each row's null flag, so a null stays a null
in-band. Where `t` has no width, the sources do not hold `n` rows between them or `kscan` refuses, the error. -/
def Opt.concat {t : QAtomicType} {n₁ n₂ : USize} (n : USize) (x : Opt t n₁) (y : Opt t n₂) :
    Except String (Opt t n) :=
  if hn : n₁.toNat + n₂.toNat = n.toNat then
    match hw : t.width with
    | some _ =>
      match h : kscan .first false t t n none [(n₁, x.enc), (n₂, y.enc)] with
      | .ok r =>
        have hc := kscan_stream_closed (s := t) hw (by rw [hw]; rfl) (n := n) (es := [(n₁, x.enc), (n₂, y.enc)])
          (by simp; exact ⟨x.wf, y.wf⟩) (by simp) (by simpa using hn)
        have hr : r.1 = streamEnc t t [(n₁, x.enc), (n₂, y.enc)] :=
          congrArg Prod.fst (Except.ok.inj (h.symm.trans hc.1))
        .ok (Opt.mk r.1 (hr ▸ hc.2.2) (hr ▸ x.stream_noMin hw y hn))
      | .error e => .error e
    | none => .error s!"concat: {repr t} has no fixed width"
  else .error s!"concat: {n₁} + {n₂} rows are not n = {n}"

/-- `Opt.concat` of two columns holding no null holds none: `kscan` of a stream over null-free sources
(`kscan_closed`). -/
theorem Opt.concat_plain {t : QAtomicType} {n₁ n₂ n : USize} {x : Opt t n₁} {y : Opt t n₂} {z : Opt t n}
    (h : Opt.concat n x y = .ok z) (hx : hasNul x.enc = false) (hy : hasNul y.enc = false) : hasNul z.enc = false := by
  unfold Opt.concat at h
  split at h
  · split at h
    · split at h
      · rename_i r hk
        cases h
        exact (kscan_closed (fun _ => ⟨by simp [hx, hy], by simp; exact ⟨x.wf, y.wf⟩⟩) (.inr (by simp [hx, hy])) hk).2.2
      · cases h
    · cases h
  · cases h

/-- CONCAT of two columns holding no null: the same stream as `Opt.concat`, not through it, because an `Arr` may hold
the word `2^63`. -/
def Arr.concat {t : QAtomicType} {n₁ n₂ : USize} (n : USize) (x : Arr t n₁) (y : Arr t n₂) : Except String (Arr t n) :=
  if hn : n₁.toNat + n₂.toNat = n.toNat then
    match hw : t.width with
    | some _ =>
      match h : kscan .first false t t n none [(n₁, x.enc), (n₂, y.enc)] with
      | .ok r =>
        have hW : ∀ p ∈ [(n₁, x.enc), (n₂, y.enc)], Enc.WF t p.1 p.2 := by simp; exact ⟨x.wf, y.wf⟩
        have hc := kscan_stream_closed (s := t) hw (by rw [hw]; rfl) (n := n) hW (by simp) (by simpa using hn)
        have hr : r.1 = streamEnc t t [(n₁, x.enc), (n₂, y.enc)] :=
          congrArg Prod.fst (Except.ok.inj (h.symm.trans hc.1))
        .ok (Arr.mk r.1 (hr ▸ hc.2.2) (kscan_closed (fun _ => ⟨by simp [x.plain, y.plain], hW⟩)
          (.inr (by simp [x.plain, y.plain])) h).2.2)
      | .error e => .error e
    | none => .error s!"concat: {repr t} has no fixed width"
  else .error s!"concat: {n₁} + {n₂} rows are not n = {n}"

/-- The count of `n₁` rows then `n₂`, the error where it does not fit a `USize`. -/
def catRows (n₁ n₂ : USize) : Except String USize :=
  if n₁.toNat + n₂.toNat < USize.size then pure (n₁.toNat + n₂.toNat).toUSize
  else .error s!"concat: {n₁} + {n₂} rows do not fit a USize"

/-- The tag column of a sum side whose `n` rows are all in one summand: every tag `s` (the positions through the post
chain `[(.and, 0), (.or, s)]`, written at `u1`); at `true` the mask owning every row. -/
def tagCol (n : USize) (s : Bool) : Except String (Arr .u1 n) :=
  colArr .first n .pos .pos .u1 .i64 [] [(.and, 0), (.or, if s then 1 else 0)]

/-- `ok` where the boolean column `b` is all `0` (`Arr.zeroK`, `Arr.noneK_get`); else the error names the first row
holding `1` (`whereCol`, one `Arr.read`). -/
def Arr.noneK {n : USize} (what : String) (b : Arr .u1 n) : Except String Unit :=
  match b.zeroK with
  | .error s => .error s
  | .ok ⟨true, _⟩ => .ok ()
  | .ok ⟨false, _⟩ => .error <| match (do
      let ⟨K, ps⟩ ← whereArr n b.enc
      if h : 0 < K.toNat then pure s!"{what}: row {← ps.read ⟨0, h⟩}"
      else pure s!"{what}: a row holds 1 and where finds none" : Except String String) with
    | .ok s | .error s => s

/-- The rows where the cell `[lo, hi)` is no slice of a payload of `m` rows (`lo < 0`, `hi < lo` or `m < hi`) as one
boolean column (`cellBadMask_get`). The compare is signed, so `m` past `2^63 - 1`, which no `i64` word exceeds, is cut
there. -/
def cellBadMask {n : USize} (m : USize) (lo hi : Arr .i64 n) : Except String (Arr .u1 n) := do
  let b₁ ← colMap .first n lo.enc lo.enc .u1 .i64 [] [(.gt, 0)]
  let b₂ ← colMap .gt n lo.enc hi.enc .u1
  let b₃ ← colMap .first n hi.enc hi.enc .u1 .i64 [] [(.lt, (min m.toNat (2 ^ 63 - 1)).toUInt64)]
  colArr .or n (← colMap .or n b₁ b₂ .u1) b₃ .u1

/-- A bound column with every row a value: itself where no row is null (`o = false`), else `max` with the constant `w`,
which reads a null as `w` (null orders below every value, `Op.nulFold`; `ColB.bound_get`): at `0` a row the column
does not own is the empty cell `[0, 0)`, at `i64` min every row reads as `ColB.get` reads it. -/
def ColB.bound (w : UInt64) : {o : Bool} → {n : USize} → ColB o .i64 n → Except String (Arr .i64 n)
  | false, _, x => pure x
  | true, n, x => do
    let c ← colConst n w
    -- not through `scanOpt`: at `w` = i64 min a null row's answer is that word, which only an `Arr` holds
    match h : kscan .max false .i64 .i64 n none [(n, Opt.enc x), (n, c)] with
    | .ok r => r.1.toArr (kscan_wf h).2 "bound: max with a constant"
    | .error s => .error s

/-- `Opt.filler t` decided: the null off `general`, at `general` its one point `()`. -/
noncomputable def Opt.fillerOk : (t : QAtomicType) → Option (El t) → Bool
  | .general, some _ => true
  | .general, none => false
  | .u1, v | .u8, v | .i16, v | .i32, v | .i64, v | .f32, v | .f64, v | .char, v | .i8, v | .sym, v | .date, v
  | .datetime, v | .nat, v => v.isNone

/-- `ColB.OwnedOn` decided over the rows `P` owns: an `Opt` leaf is no null on `P` and `Opt.fillerOk` off it. -/
noncomputable def ColB.ownedOk : {o : Bool} → {t : QAtomicType} → {n : USize} → ColB o t n → (Fin n.toNat → Bool) → Bool
  | false, _, _, _, _ => true
  | true, t, n, x, P => (List.finRange n.toNat).all fun i =>
    if P i then (Opt.get x i).isSome else Opt.fillerOk t (Opt.get x i)

/-- `ColB.ownedOk` through the kernels (`ColB.ownedOkK_ok`), `P` a boolean column: the rows where `P` and the null mask
agree are bad (an owned null, an unowned value); at `general`, whose filler is a value, every null row. -/
def ColB.ownedOkK : {o : Bool} → {t : QAtomicType} → {n : USize} → ColB o t n → Arr .u1 n → Except String Unit
  | false, _, _, _, _ => .ok ()
  | true, t, n, x, P => do
    let m ← Opt.nulMask x
    if t = .general then m.noneK "owned: a null cell" else
    (← colArr .eq n P.enc m.enc .u1).noneK "owned: a null cell owned, or a value cell not owned"

/-- The cell clause of an `arr` or `fix F` side over the rows `P` owns: its bounds hold no unowned null and each owned
cell `[lo, hi)` is a slice of the `m` payload rows. -/
noncomputable def cellsBoundsOk {o : Bool} {n : USize} (m : USize) (lo hi : ColB o .i64 n) (P : Fin n.toNat → Bool) : Bool :=
  ColB.ownedOk lo P && ColB.ownedOk hi P &&
    (List.finRange n.toNat).all fun i => !P i || decide (0 ≤ (ColB.get lo i).toInt ∧
      (ColB.get lo i).toInt ≤ (ColB.get hi i).toInt ∧ (ColB.get hi i).toInt ≤ (m.toNat : Int))

/-- Whether a cell side's bounds `lo`, `hi` are in the writers' layout (`Kernel.foROk`, so `Enc.Valid`): it reads their
metadata and pack sizes, no element. A literal's bounds enter here as a file's enter `Db.ownMap`. -/
def cellsLayoutOk {o : Bool} {n : USize} (lo hi : ColB o .i64 n) : Bool :=
  Kernel.foROk n (ColB.enc lo) && Kernel.foROk n (ColB.enc hi)

/-- `cellsBoundsOk` through the kernels (`cellsBoundsOkK_ok`), `P` a boolean column: each bound owned on `P`
(`ColB.ownedOkK`), and no row of `P` in `cellBadMask` of the bounds read as `ColB.get` reads them (`ColB.bound` at
`i64` min, so a null row, which `P` does not hold, is read and masked rather than refused by the compares). -/
def cellsBoundsOkK {o : Bool} {n : USize} (m : USize) (lo hi : ColB o .i64 n) (P : Arr .u1 n) : Except String Unit := do
  ColB.ownedOkK lo P
  ColB.ownedOkK hi P
  let b ← cellBadMask m (← ColB.bound 0x8000000000000000 lo) (← ColB.bound 0x8000000000000000 hi)
  (← colArr .and n b.enc P.enc .u1).noneK "cells: an owned cell [lo, hi) is no slice of the payload"

/-- A sum side's clause over the rows `P` owns, from the view of its columns (`cx`, `cy` the summands'): the band holds
no null on `P`, or the tag is `false` off `P` and each summand owns the rows of `P` its tag names. -/
noncomputable def sumCellsOk {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    (cx : {l : USize} → va l → (Fin l.toNat → Bool) → Bool) (cy : {l : USize} → vb l → (Fin l.toNat → Bool) → Bool)
    (P : Fin n.toNat → Bool) : SV va vb n bd → Bool
  | .opt _ x => (List.finRange n.toNat).all fun i => P i || (Opt.get x i).isNone
  | .gen _ tag x y => (List.finRange n.toNat).all (fun i => P i || !tag.get i) &&
    cx x (fun i => P i && !tag.get i) && cy y (fun i => P i && tag.get i)

/-- `sumCellsOk` through the kernels (`sumCellsOkK_ok`), `P` a boolean column: no row is off `P` and a value
(`¬(P ∨ null)`, one `.or` with the post step `.not`), or off `P` and tagged (`.lt`), and each summand passes on
`P ∧ ¬tag` (`.gt`) and `P ∧ tag` (`.and`). -/
def sumCellsOkK {va vb : USize → Type} {n : USize} {bd : Option QAtomicType}
    (cx : {l : USize} → va l → Arr .u1 l → Except String Unit) (cy : {l : USize} → vb l → Arr .u1 l → Except String Unit)
    (P : Arr .u1 n) : SV va vb n bd → Except String Unit
  | .opt _ x => do
    (← colArr .or n P.enc (← Opt.nulMask x).enc .u1 .i64 [] [(.not, 0)]).noneK "sum: a value in a row not owned"
  | .gen _ tag x y => do
    (← colArr .lt n P.enc tag.enc .u1).noneK "sum: a tagged row not owned"
    cx x (← colArr .gt n P.enc tag.enc .u1)
    cy y (← colArr .and n P.enc tag.enc .u1)

mutual
/-- `ValsB.WFOn` decided over the rows `P` owns (`ValsB.cellsOkOn_wf`): the cell clause of an `arr` or `fix F` side (of
`fix F` each owned cell one tree, `cellTreeBad`, and `d` its depths, `cellDepthBad`) with its bounds in the
writers' layout (`cellsLayoutOk`), the filler clause of a leaf (`ColB.ownedOk`), the tag `false` off `P` and each summand owning the rows of `P` its tag names. -/
noncomputable def ValsB.cellsOkOn : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → (Fin n.toNat → Bool) → Bool
  | _, .atom _, _, x, P => ColB.ownedOk x P
  | _, .one, _, _, _ => true
  | _, .fix F, _, ⟨m, lo, hi, d, f⟩, P => cellsBoundsOk m lo hi P && (cellTreeBad F lo hi f P).isNone &&
      (cellDepthBad F lo hi d f P).isNone && (Lang.PF.cellsOkOn f fun _ => true) && cellsLayoutOk lo hi
  | _, .prod _ _, _, x, P => ValsB.cellsOkOn x.1 P && ValsB.cellsOkOn x.2 P
  | _, .arr _, _, ⟨m, lo, hi, f⟩, P => cellsBoundsOk m lo hi P && (ValsB.cellsOkOn f fun _ => true) &&
      cellsLayoutOk lo hi
  -- the `arr` clause and each owned cell ascending (`ValsB.WFOn`): strictly in a set, by key in a bag
  | _, .set b, n, ⟨m, lo, hi, f⟩, P => cellsBoundsOk m lo hi P && (ValsB.cellsOkOn f fun _ => true) &&
      ((List.finRange n.toNat).all fun i => !P i || decide ((sliceRows lo hi i (ValsB.row f)).Pairwise b.lt)) &&
      cellsLayoutOk lo hi
  | _, .bag b, n, ⟨m, lo, hi, f⟩, P => cellsBoundsOk m lo hi P && (ValsB.cellsOkOn f fun _ => true) &&
      ((List.finRange n.toNat).all fun i =>
        !P i || decide ((sliceRows lo hi i (ValsB.row f)).Pairwise fun x y => b.key x ≤ b.key y)) &&
      cellsLayoutOk lo hi
  | _, .vec k _, n, ⟨m, lo, hi, f⟩, P => cellsBoundsOk m lo hi P && (ValsB.cellsOkOn f fun _ => true) &&
      ((List.finRange n.toNat).all fun i => !P i || decide ((sliceRows lo hi i (ValsB.row f)).length = k)) &&
      cellsLayoutOk lo hi
  | _, .nonEmpty _, n, ⟨m, lo, hi, f⟩, P => cellsBoundsOk m lo hi P && (ValsB.cellsOkOn f fun _ => true) &&
      ((List.finRange n.toNat).all fun i => !P i || decide (sliceRows lo hi i (ValsB.row f) ≠ [])) &&
      cellsLayoutOk lo hi
  | _, .sum a b, _, s, P => sumCellsOk (fun x P => ValsB.cellsOkOn (o := true) (A := a) x P)
      (fun y P => ValsB.cellsOkOn (o := true) (A := b) y P) P (ValsB.view s)
/-- `ValsB.cellsOkOn` of the columns of `F`'s shape rows. -/
noncomputable def Lang.PF.cellsOkOn : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n →
    (Fin n.toNat → Bool) → Bool
  | _, _, .one, _, _, _ => true
  | _, _, .const _, _, x, P => ValsB.cellsOkOn x P
  | _, _, .X _, _, _, _ => true
  | _, _, .sum f g _, _, s, P => sumCellsOk (fun x P => Lang.PF.cellsOkOn (o := true) (F := f) x P)
      (fun y P => Lang.PF.cellsOkOn (o := true) (F := g) y P) P (scView _ s)
  | _, _, .prod _ _ _, _, x, P => Lang.PF.cellsOkOn x.1 P && Lang.PF.cellsOkOn x.2 P
end

/-- `Vals.WF` decided (`Vals.cellsOk_wf`), for a table no `readVals` read (a literal, a universe); the check that
runs is `ValsB.cellsOkK`. -/
noncomputable def ValsB.cellsOk {A : Obj} {n : USize} (x : Vals A n) : Bool := ValsB.cellsOkOn x fun _ => true

/-- The words of `x` with `s` added: one `kscan` whose post chain adds `s` (`colMap_const_eq`). -/
def Arr.shift {n : USize} (s : UInt64) (x : Arr .i64 n) : Except String (Arr .i64 n) :=
  colArr .first n x.enc x.enc .i64 .i64 [] [(.add, s)]

/-- The words of `x` clamped into `[0, c]` (`max` with `0`, then `min` with `c`), then `s` added: one `kscan` whose post
chain holds the three constants (`colMap_const_eq`). -/
def Arr.clampShift {n : USize} (c s : UInt64) (x : Arr .i64 n) : Except String (Arr .i64 n) :=
  colArr .first n x.enc x.enc .i64 .i64 [] [(.max, 0), (.min, c), (.add, s)]

/-- The sources of `colPrefix`'s `kscan` (the zero column and `a`) hold no null where `a` holds none: `hF` for `kscan`. -/
theorem colPrefix_hF {op : Op} {n : USize} {a z : Enc} (hz : colConst n 0 = .ok z)
    (hF : op.nulFold = none ∨ hasNul a = false) :
    op.nulFold = none ∨ ∀ p ∈ [(n, z), (n, a)], hasNul p.2 = false :=
  hF.imp_right fun ha p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Verify.kscatter_plain hz rfl
    · exact ha

/-- `colPrefix`'s answer is a column every kernel reads, `Enc.WF` at `i64`, holding no null (`kscan_closed`). -/
theorem colPrefix_closed {op : Op} {n : USize} {a o : Enc} (h : colPrefix op n a = .ok o) (ho : op ≠ .first := by decide)
    (hF : op.nulFold = none ∨ hasNul a = false := by nulfree) :
    Kernel.Enc.Valid n o ∧ Enc.WF .i64 n o ∧ hasNul o = false := by
  unfold colPrefix at h; simp only [bind, Except.bind] at h; split at h; · cases h
  rename_i z hz
  split at h; · cases h
  rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  have hF' := colPrefix_hF hz hF
  exact kscan_closed (fun h => absurd h (by rw [kscanStream_ne ho _ _ _]; decide)) hF' hr

/-- `colPrefixN`'s column is `colPrefix`'s, a column every kernel reads and holding no null. -/
theorem colPrefixN_closed {op : Op} {n : USize} {a o : Enc} {c : Nat} (h : colPrefixN op n a = .ok (o, c))
    (ho : op ≠ .first := by decide) (hF : op.nulFold = none ∨ hasNul a = false := by nulfree) :
    Kernel.Enc.Valid n o ∧ Enc.WF .i64 n o ∧ hasNul o = false := by
  unfold colPrefixN at h; simp only [bind, Except.bind] at h; split at h; · cases h
  rename_i z hz
  split at h; · cases h
  rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
  exact kscan_closed (fun h => absurd h (by rw [kscanStream_ne ho _ _ _]; decide)) (colPrefix_hF hz hF) hr

/-- The count of the `n` rows `tag` gives to the summand `s`: `tag`'s words (`.not` of them at `s = false`), their running sum's
last word (`colTotal .add`); past `2^63` rows, which a signed count cannot reach, the error. -/
def tagCount (n : USize) (s : Bool) (tag : Arr .u1 n) : Except String Nat :=
  if 2 ^ 63 ≤ n.toNat then .error s!"count: {n} rows, past an Int64 count" else do
    colTotal .add n (← kscan .first false .i64 .i64 n none [(n, tag.enc)] [] (if s then [] else [(.not, 0)])).1

/-- The positions `0 … n-1`: `Enc.pos`, which stores nothing and a kernel reads as its loop index, so a frame's key
costs no row (a `foR` copy would write all `n` words). -/
def Arr.pos (n : USize) : Except String (Arr .i64 n) := .ok ⟨.pos, trivial, rfl⟩

/-- The words of the nullable `x` with `s` added: `Arr.shift` over `Opt`, a null staying null (`scanOpt`, as `add` wraps
and a sum may land on `2^63`). The op is `max` of `x` with itself, the identity on a word, not `first`: `first` refuses a
null row (`noNul`), `max` orders it. -/
def Opt.shift {n : USize} (s : UInt64) (x : Opt .i64 n) : Except String (Opt .i64 n) :=
  scanOpt .max false .i64 .i64 n none [(n, x.enc), (n, x.enc)] [] [(.add, s)]

/-- CONCAT of two atom columns at ownership `o`: `Arr.concat`, or `Opt.concat` where a row may be null. -/
def ColB.concat : {o : Bool} → {t : QAtomicType} → {n₁ n₂ : USize} → (n : USize) → ColB o t n₁ → ColB o t n₂ →
    Except String (ColB o t n)
  | false, _, _, _, n, x, y => Arr.concat n x y
  | true, _, _, _, n, x, y => Opt.concat n x y

/-- A long column's words with `s` added, at ownership `o`. -/
def ColB.shift : {o : Bool} → {n : USize} → UInt64 → ColB o .i64 n → Except String (ColB o .i64 n)
  | false, _, s, x => Arr.shift s x
  | true, _, s, x => Opt.shift s x

/-- The cells of two `arr` or `fix F` sides concatenated: the payload count by `catRows`, `lo` and `hi` as one column
each, the second's shifted past the first payload (`Vals.WF`: each cell already inside its own payload, so none reads the
other's), and the payload by `cat` at that count; a payload past `2^63` rows, which an `Int64` bound cannot reach, is the
error. -/
def catCells {o : Bool} {n₁ n₂ : USize} {β : USize → Type} (n m₁ m₂ : USize) (lo₁ hi₁ : ColB o .i64 n₁)
    (lo₂ hi₂ : ColB o .i64 n₂) (cat : (p : USize) → Except String (β p)) :
    Except String ((m : USize) × ColB o .i64 n × ColB o .i64 n × β m) :=
  if m₁.toNat + m₂.toNat < 2 ^ 63 then do
    let p ← catRows m₁ m₂
    let lo ← ColB.concat n lo₁ (← ColB.shift m₁.toUInt64 lo₂)
    let hi ← ColB.concat n hi₁ (← ColB.shift m₁.toUInt64 hi₂)
    pure ⟨p, lo, hi, ← cat p⟩
  else .error s!"concat: {m₁} + {m₂} payload rows, past an Int64 bound"

/-- The positions `0 … p-1` as a payload of type `b`: an `i64` one only (`Vals.isSpan`). -/
def Vals.pos? : {b : Obj} → (p : USize) → Option (Except String (Vals b p))
  | .atom .i64, p => some (Arr.pos p)
  | _, _ => none

/-- `catCells` of two cell sides with payloads `f₁`, `f₂` (`cat` joins them), but where every row is owned and both
payloads are positions (`Vals.isSpan`): the joined payload is the positions `Arr.pos` of `m₁ + m₂` rows and `lo`, `hi`
are joined unshifted, since a cell `[lo, hi)` holds `lo … hi-1` in either payload, so no payload row is read or
written. -/
def cellsCat {o : Bool} {b : Obj} {n₁ n₂ : USize} (n m₁ m₂ : USize) (lo₁ hi₁ : ColB o .i64 n₁)
    (lo₂ hi₂ : ColB o .i64 n₂) (f₁ : Vals b m₁) (f₂ : Vals b m₂) (cat : (p : USize) → Except String (Vals b p)) :
    Except String ((m : USize) × ColB o .i64 n × ColB o .i64 n × Vals b m) :=
  if !o && Vals.isSpan f₁ && Vals.isSpan f₂ && decide (m₁.toNat + m₂.toNat < 2 ^ 63) then do
    let p ← catRows m₁ m₂
    match Vals.pos? (b := b) p with
    | some F => pure ⟨p, ← ColB.concat n lo₁ lo₂, ← ColB.concat n hi₁ hi₂, ← F⟩
    | none => catCells n m₁ m₂ lo₁ hi₁ lo₂ hi₂ cat
  else catCells n m₁ m₂ lo₁ hi₁ lo₂ hi₂ cat

/-- A sum side's columns concatenated from the views of the two, `cx`, `cy` concatenating the summands. -/
def sumCatOf {va vb : USize → Type} {n₁ n₂ : USize} {bd : Option QAtomicType} (n : USize)
    (cx : va n₁ → va n₂ → Except String (va n)) (cy : vb n₁ → vb n₂ → Except String (vb n)) :
    SV va vb n₁ bd → SV va vb n₂ bd → Except String (SumCols va vb n bd)
  | .opt h x₁, .opt h' x₂ => (fun x => (SV.opt (va := va) (vb := vb) h x).cols) <$>
      Opt.concat n x₁ (Option.some.inj (h'.symm.trans h) ▸ x₂)
  | .opt h _, .gen h' .. | .gen h' .., .opt h _ => absurd (h.symm.trans h') nofun
  | .gen h tag₁ x₁ y₁, .gen _ tag₂ x₂ y₂ =>
    do pure (SV.gen h (← Arr.concat n tag₁ tag₂) (← cx x₁ x₂) (← cy y₁ y₂)).cols

mutual
/-- The rows of `x`, then those of `y`, as `n` rows: `ColB.concat` of each atom column. An `arr` side
concatenates its payloads (`catCells`, the recursive call), a `fix F` side its `d` and the columns of its shape rows. A
`sum` side concatenates its tags and each summand column. -/
def ValsB.concat : {o : Bool} → {A : Obj} → {n₁ n₂ : USize} → (n : USize) → ValsB o A n₁ → ValsB o A n₂ →
    Except String (ValsB o A n)
  | _, .atom _, _, _, n, x, y => ColB.concat n x y
  | _, .prod _ _, _, _, n, x, y => do pure (← ValsB.concat n x.1 y.1, ← ValsB.concat n x.2 y.2)
  | _, .arr _, _, _, n, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩ =>
    cellsCat n m₁ m₂ lo₁ hi₁ lo₂ hi₂ f₁ f₂ fun p => ValsB.concat p f₁ f₂
  | _, .set _, _, _, n, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩ =>
    cellsCat n m₁ m₂ lo₁ hi₁ lo₂ hi₂ f₁ f₂ fun p => ValsB.concat p f₁ f₂
  | _, .nonEmpty _, _, _, n, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩
  | _, .vec _ _, _, _, n, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩
  | _, .bag _, _, _, n, ⟨m₁, lo₁, hi₁, f₁⟩, ⟨m₂, lo₂, hi₂, f₂⟩ =>
    cellsCat n m₁ m₂ lo₁ hi₁ lo₂ hi₂ f₁ f₂ fun p => ValsB.concat p f₁ f₂
  | _, .sum a b, _, _, n, s₁, s₂ => sumCatOf n (fun x y => ValsB.concat (o := true) (A := a) n x y)
      (fun x y => ValsB.concat (o := true) (A := b) n x y) (ValsB.view s₁) (ValsB.view s₂)
  | _, .one, _, _, _, _, _ => pure ()
  | _, .fix F, _, _, n, ⟨m₁, lo₁, hi₁, d₁, f₁⟩, ⟨m₂, lo₂, hi₂, d₂, f₂⟩ =>
    catCells (β := fun p => Arr .i64 p × Lang.PF.Cols false F p) n m₁ m₂ lo₁ hi₁ lo₂ hi₂
      fun p => do pure (← Arr.concat p d₁ d₂, ← Lang.PF.concat p f₁ f₂)
/-- `ValsB.concat` of the columns of `F`'s shape rows. -/
def Lang.PF.concat : {o b : Bool} → {F : Lang.PF Obj b} → {n₁ n₂ : USize} → (n : USize) → Lang.PF.Cols o F n₁ →
    Lang.PF.Cols o F n₂ → Except String (Lang.PF.Cols o F n)
  | _, _, .one, _, _, _, _, _ => pure ()
  | _, _, .const _, _, _, n, x, y => ValsB.concat n x y
  | _, _, .X _, _, _, _, _, _ => pure ()
  | _, _, .sum f g _, _, _, n, s₁, s₂ => sumCatOf n (fun x y => Lang.PF.concat (o := true) (F := f) n x y)
      (fun x y => Lang.PF.concat (o := true) (F := g) n x y) (scView _ s₁) (scView _ s₂)
  | _, _, .prod _ _ _, _, _, n, x, y => do pure (← Lang.PF.concat n x.1 y.1, ← Lang.PF.concat n x.2 y.2)
end

-- `kscan` takes a sparse `Arr.bools` column (width 1) as `seg`: segments start at rows 0, 1000 and 1500
-- of 3000, so block 0 is a mixed bitmap block and block 2 an all-0 block at width 0. The seed column (positions)
-- starts each segment and the positions are added: row `r` of the segment from `s` is `s + (s + … + r)`
#guard (scanArr .add false .i64 .i64 3000 (some (Arr.bools 3000 fun i => i == 0 || i == 1000 || i == 1500).enc)
    [(3000, .pos), (3000, .pos)]).toOption.map Arr.toList ==
  some ((List.range 3000).map fun r =>
    let s := if r < 1000 then 0 else if r < 1500 then 1000 else 1500
    Int64.ofNat (s + (s + r) * (r + 1 - s) / 2))
-- a sparse `u1` kscan answer, one `1` a block of 1024 (8-byte words: width 1 a block), read back by
-- `Arr.toList`'s decode and by `Arr.read` through the kernels
#guard (scanArr .first false .i64 .u1 3000 none [(3000, .pos), (3000, .pos)] [] [(.and, 1023), (.eq, 5)]).toOption.map
    (fun x => (x.toList, (List.ofFn fun i => (x.read i).toOption) == x.toList.map some)) ==
  some ((List.range 3000).map (· % 1024 == 5), true)

end Rel
