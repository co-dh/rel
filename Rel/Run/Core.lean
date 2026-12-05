module

/-
  The RelRep core: a relation is a key and a value column of one length `n` over the positions
  `0 … n-1`, `R x y ↔ ∃ i, key.get i = x ∧ val.get i = y` — a tabulation, `key° ≫ val = R`.
  Columns are qlean's `Column`s in whatever encoding carries them; an element is read through
  `Column.get` (qlean's one-element reader over `bitsAt`/`bitAt`/`foRBits`), never
  `Column.atoms`. Lists exist in proofs only (`toList`).
-/
public import Rel.Kernel.Dep.Monadic
public import Rel.KernelSpec.Alp
public import Rel.KernelSpec.SymFind
public import Rel.KernelSpec.Gather
public import Rel.KernelSpec.Closure
public import Rel.Kernel.Asc
public import Rel.Kernel.Db.Own

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section


namespace Rel

open Rel Rel.Dep

/-- The row count from which `expandNote` warns. -/
def expandWarnRows : Nat := 1000000

/-- `expandNote`'s code: `k ()`, after a line on stderr where `rows` reaches `expandWarnRows`. -/
def expandNoteImpl {α : Type u} (what : String) (rows : Nat) (k : Unit → α) : α :=
  if expandWarnRows ≤ rows then dbgTrace s!"rel: warning: {what} expanded to {rows} rows" k else k ()

/-- The one place the run path turns a form that is not rows — a bit matrix (`Tab.ofBits`), a product of value sets
    (`Vals.cross`: `⊤`, a universe of a product), the groups of a composition (`expand`) — into `rows` rows. It is
    `k ()`; its code (`expandNoteImpl`) also warns past `expandWarnRows`, so an expansion cannot slow a program
    silently. Reducible, so a proof about a body that calls it reads `k ()` and never names it. -/
@[reducible, implemented_by expandNoteImpl]
def expandNote {α : Type u} (what : String) (rows : Nat) (k : Unit → α) : α := k ()

/-- An element of a column of type `t`: qlean's `Carrier`, `()` at the placeholder `general`. -/
abbrev El := Carrier

/-- A vector of `n` elements of type `t`: the encoded column itself, `Enc.WF` saying it holds `n` elements of `t`
    (`t` and `n` live in the type, never in a header beside the payload). Its payload
    holds no flagged block (`Kernel.hasNul`): an `Arr t n` is the atom object `t`, and only `1+t` holds the in-band
    null (design card "1+atom", decision K). -/
abbrev Arr (t : QAtomicType) (n : USize) := {e : Enc // Enc.WF t n e ∧ Kernel.hasNul e = false}

/-- The block starts a whole-column reader computes once (`Column.blockStarts`); `#[]` where the payload has no block. -/
@[run_legacy]
def _root_.Rel.Enc.starts : Enc → Array Nat
  | .foR md _ => Column.blockStarts md
  | _ => #[]

/-- Row `i` of the payload `e` of `n` rows through the kernels: the one-row column `kgather` takes from it (null flag
    moved with the word), and that row's 64-bit word, decoded from the one-row answer by `Coc.decode`. -/
def _root_.Rel.Enc.row (n : USize) (e : Enc) (i : Nat) : Except String (Enc × UInt64) := do
  let g ← Kernel.kgather 1 (Kernel.Coc.encode (USize.ofNat32 8 (by decide)) (Column.pushBits .empty i.toUInt64 8)) n e
  pure (g, Column.bitsAt (Kernel.Coc.decode (USize.ofNat32 8 (by decide)) g 1) 0 8)

namespace Arr

variable {t : QAtomicType} {n : USize}

/-- The payload. -/
def enc (x : Arr t n) : Enc := x.1

/-- The payload agrees with the type. -/
theorem wf (x : Arr t n) : Enc.WF t n x.enc := x.2.1

/-- The payload holds no null: no block is flagged. -/
theorem plain (x : Arr t n) : Kernel.hasNul x.enc = false := x.2.2

/-- `e` as a column of `n` elements of `t`. -/
def mk (e : Enc) (h : Enc.WF t n e) (hN : Kernel.hasNul e = false) : Arr t n := ⟨e, h, hN⟩

/-- Element `i`, `starts` the block starts of `x.enc` (`Enc.starts`) hoisted by a caller that reads every row, or `#[]`
    (`get`) for a single read. At an atom type it is `Enc.get`'s atom at `i` read back at the index; the
    fallback, the atom of zero bits, is unreachable under `wf`; `general` has the one point `()`. -/
@[run_legacy]
def getWith (starts : Array Nat) (x : Arr t n) (i : Fin n.toNat) : El t :=
  match t, x with
  | .general, _ => ()
  | t, x => ((Enc.get t n x.enc i starts).bind fun a => Carrier.of? t a).getD default

/-- Element `i` of a single read: no hoisted block starts. -/
def get (x : Arr t n) (i : Fin n.toNat) : El t := x.getWith #[] i

/-- `get` through the kernels (`Enc.row`): an error where `kgather` refuses the layout, else `get` (`Arr.read_sound`). -/
def read (x : Arr t n) (i : Fin n.toNat) : Except String (El t) := (t.ofBits ·.2) <$> x.enc.row n i

/-- `get` at an atom type: `Enc.get`'s atom read back at `t`. -/
theorem get_ne (x : Arr t n) (i : Fin n.toNat) (h : t ≠ .general) :
    x.get i = ((Enc.get t n x.enc i).bind fun a => Carrier.of? t a).getD default := by
  cases t <;> first | exact absurd rfl h | rfl

/-- The elements in position order, for proofs only. -/
def toList (x : Arr t n) : List (El t) := List.ofFn x.get


-- Kept with no caller: the specification of `Arr` as a `List`, `Arr` the implementation, `List` for proofs.

/-- The list as a relation from its positions: `x i y ↔ x[j] = y` at the `j` with `Int64.ofNat j = i`. -/
def Holds (x : Arr t n) (i : Int64) (y : El t) : Prop := ∃ j : Fin n.toNat, Int64.ofNat j = i ∧ x.get j = y


/-- A payload as an `Arr`, the one way in: `Enc.WF` is decided (`Enc.wf?`), never assumed; `what` names the producer
    in the error. -/
@[run_legacy]
def of (t : QAtomicType) (n : USize) (e : Enc) (what : String) : Except String (Arr t n) :=
  match Enc.wf? t n e with
  | some ⟨h⟩ =>
    if hN : Kernel.hasNul e = false then .ok ⟨e, h, hN⟩
    else .error s!"{what}: a column holding a null, and its type has none"
  | none => .error s!"{what}: a payload that is not {n} well-formed elements of {repr t} (`Enc.wf?` refuses its blocks)"

end Arr

/-- A nullable column of `n` elements of `t`: the side `1+t` (`Obj.opt (.atom t)`) as ONE column (design card
    "1+atom", decision K), `Arr t n` without its no-null clause. A null row holds its block's top residual
    (`Column.foRNul`), so a kernel moves and tests it on the encoding. -/
abbrev Opt (t : QAtomicType) (n : USize) := {e : Enc // Enc.WF t n e}

namespace Opt

variable {t : QAtomicType} {n : USize}

/-- The payload, as `Arr.enc`. -/
def enc (x : Opt t n) : Enc := x.1

theorem wf (x : Opt t n) : Enc.WF t n x.enc := x.2

/-- `e` under the header `t`, `n`. -/
def mk (e : Enc) (h : Enc.WF t n e) : Opt t n := ⟨e, h⟩

/-- What a row `Opt.fill` writes reads as: the null, or at `general`, which has no null, its `default`. -/
def filler : (t : QAtomicType) → Option (El t)
  | .general => some ()
  | _ => none

/-- A column with no null as a nullable one: `inl`, which leaves the storage as it is. -/
def ofArr (x : Arr t n) : Opt t n := ⟨x.1, x.2.1⟩

/-- Whether row `i` is the null: tested on the block (`Column.foRNul`: flagged, unpatched, top residual), never
    decoded. Only a `foR` payload holds one. `starts` as `Arr.getWith`. -/
@[run_legacy]
def isNulWith (starts : Array Nat) (x : Opt t n) (i : Nat) : Bool := match x.enc with
  | .foR md pk => Column.foRNul md pk starts i
  | _ => false

/-- `isNulWith` of a single read: no hoisted block starts. -/
def isNul (x : Opt t n) (i : Nat) : Bool := x.isNulWith #[] i

/-- Row `i` as `t+1`: `none` at the null, else `Arr.get`'s element (`foROpt` read back at `t`). `starts` as
    `Arr.getWith`. -/
@[run_legacy]
def getWith (starts : Array Nat) (x : Opt t n) (i : Fin n.toNat) : Option (El t) :=
  if x.isNulWith starts i then none else some (match t, x with
    | .general, _ => ()
    | t, x => ((Enc.get t n x.enc i starts).bind fun a => Carrier.of? t a).getD default)

/-- Row `i` of a single read: no hoisted block starts. -/
def get (x : Opt t n) (i : Fin n.toNat) : Option (El t) := x.getWith #[] i

/-- `get`'s body at the single-read `#[]`: the null test, else the element read back at `t`. -/
theorem get_eq (x : Opt t n) (i : Fin n.toNat) : x.get i = if x.isNul i then none else some (match t, x with
    | .general, _ => ()
    | t, x => ((Enc.get t n x.enc i).bind fun a => Carrier.of? t a).getD default) := rfl

/-- `get` through the kernels: the gathered row's null flag is its one-row `kscan .null` (`Opt.read_sound`). -/
def read (x : Opt t n) (i : Fin n.toNat) : Except String (Option (El t)) := do
  let (g, w) ← x.enc.row n i
  let r ← Kernel.kscan .null false .i64 .u1 1 none [(1, g)]
  pure (if r.2 == some 1 then none else some (t.ofBits w))

/-- `isNul` of every row as a boolean column, one `kscan .null` on the blocks (`Opt.nulMask_get`). -/
def nulMask (x : Opt t n) : Except String (Arr .u1 n) :=
  match h : Kernel.kscan .null false .i64 .u1 n none [(n, x.enc)] with
  | .ok r => .ok ⟨r.1, (Verify.kscan_closed (fun h => by simp [Kernel.kscanStream] at h) (.inl rfl) h).2⟩
  | .error s => .error s

end Opt


/-- `xs` as a dense long payload, eight bytes each: the literal columns of every module's checks. -/
def packLongs (xs : List Int64) : ByteArray := xs.foldl (fun b x => Column.pushBits b x.toUInt64 8) .empty

theorem packLongs_size (xs : List Int64) : (packLongs xs).size = 8 * xs.length := by
  suffices ∀ b : ByteArray, (xs.foldl (fun b x => Column.pushBits b x.toUInt64 8) b).size = b.size + 8 * xs.length by
    simpa [packLongs] using this .empty
  induction xs with
  | nil => simp
  | cons x xs ih => intro b; rw [List.foldl_cons, ih, Column.pushBits_size, List.length_cons]; omega

/-- `encodeAt lg` records `lg` in its metadata: `foRMeta_reads` at the block widths `planBlock_bounds` caps
    at 64, the step `Verify.foRWF_encode` takes inside its proof. -/
theorem lgAt_encodeAt (lg : Nat) (hlg : lg < 2 ^ 64) (width : USize) (hw : width.toNat ≤ 8) (x : ByteArray)
    {patch : Bool} : Column.lgAt (Kernel.Coc.encodeAt lg width x patch).1 = lg := by
  have hKp : 0 < 2 ^ lg := Nat.two_pow_pos lg
  simp only [Kernel.Coc.encodeAt, Nat.one_shiftLeft]
  generalize width.toNat = w at hw ⊢
  generalize x.size / w = n
  refine (Verify.foRMeta_reads lg hlg _ n _ fun b h => ?_).2.1
  simp only [Array.size_map, Array.size_range] at h
  simp only [Array.getElem_map, Verify.getElem_range]
  exact Nat.lt_of_le_of_lt (Verify.planBlock_bounds Int64.minValue lg w n _ x b (Verify.mul_lt_of_lt_cdiv hKp h)).2.1
    (by decide)

/-- `encode`'s metadata passes `Enc.WF`'s `lgOk`: it is `encodeAt` at `Column.lgEnc`, patched or not. -/
theorem lgOk_encode (width : USize) (hw : width.toNat ≤ 8) (x : ByteArray) {patch : Bool} :
    Column.lgOk (Kernel.Coc.encodeAt Column.lgEnc width x patch).1 = true := by
  rw [Column.lgOk, lgAt_encodeAt _ (by decide) _ hw]; rfl

/-- A dense payload `b` of `n` elements of a fixed-width type `t` other than `u1`, `w` bytes each, Frame-of-Reference
    encoded at `w` is well formed at `n`: every such column the runtime builds (`Arr.ofBytes`), which `decide` cannot
    evaluate through `Coc.encode`. -/
theorem foRBytes_wf (t : QAtomicType) (hu : t ≠ .u1 ∧ t.width.isSome) (b : ByteArray) {n : USize}
    (hn : b.size = t.width.getD 0 * n.toNat) : Enc.WF t n (Kernel.Coc.encode (t.width.getD 0).toUSize b) := by
  have hw : 0 < t.width.getD 0 ∧ t.width.getD 0 ≤ 8 := by cases t <;> simp [QAtomicType.width] at hu ⊢
  simp only [Kernel.Coc.encode]
  generalize ((t.width.getD 0).toUSize.toNat != 1) = pt
  have h := Verify.nblk_encode Column.lgEnc (by decide) _ hw.1 hw.2 b (patch := pt) (nul := .empty) (least := Int64.minValue)
  rw [hn, Nat.mul_div_cancel_left _ hw.1] at h
  have hk : n.toNat ≤ Column.blk (Kernel.Coc.encodeAt Column.lgEnc (t.width.getD 0).toUSize b pt).1 *
      Column.nblk (Kernel.Coc.encodeAt Column.lgEnc (t.width.getD 0).toUSize b pt).1 := by
    rw [h.1, h.2.1]; simp only [Column.lgEnc, Nat.reducePow]; omega
  have hl := lgOk_encode (t.width.getD 0).toUSize (by
    rw [USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hw.2 (Nat.lt_of_lt_of_le (by decide) USize.le_size))]; exact hw.2) b
    (patch := pt)
  have hN : ∀ c < Column.nblk (Kernel.Coc.encodeAt Column.lgEnc (t.width.getD 0).toUSize b pt).1,
      Column.nulAt (Kernel.Coc.encodeAt Column.lgEnc (t.width.getD 0).toUSize b pt).1 c = false :=
    Verify.nulAt_encodeAt_empty Column.lgEnc (by decide) _ hw.1 hw.2 b
  cases t <;> simp only [Enc.WF] <;> first
    | exact absurd rfl hu.1 | exact absurd hu.2 (by decide)
    | exact ⟨rfl, fun h => absurd h (by decide), hk, hl, fun c hc h => absurd ((hN c hc).symm.trans h) Bool.false_ne_true⟩

/-- A dense payload encoded at `w` bytes holds no null: the encoder flags no block without a null bitmap. Stated on
    `encode` itself, so a caller at a literal width unifies it without evaluating the encoder. -/
theorem encode_plain (w : Nat) (hw : 0 < w ∧ w ≤ 8) (b : ByteArray) :
    Kernel.hasNul (Kernel.Coc.encode w.toUSize b) = false :=
  Verify.hasNul_of_nulAt (Verify.nulAt_encodeAt_empty Column.lgEnc (by decide) w hw.1 hw.2 b)

/-- `foRBits` with no hoisted table reads the start `blockStarts` holds (`blockStarts_get`), so
    `Column.get`'s `#[]` and the kernels' table are one decode. -/
theorem foRBits_starts (md pk : ByteArray) (i : Nat) :
    Column.foRBits md pk #[] i = Column.foRBits md pk (Column.blockStarts md) i := by
  have hs : (Column.blockStarts md).size = Column.nblk md + 1 := (Verify.blockStarts_fold md (Column.nblk md)).2.1
  unfold Column.foRBits
  by_cases h : i / Column.blk md ≤ Column.nblk md
  · simp [Verify.blockStarts_get md h, Verify.blockStarts_get md (Nat.le_refl _)]
  · simp [Verify.blockStarts_get md (Nat.le_refl _), Array.getElem?_eq_none (show (Column.blockStarts md).size ≤ i / Column.blk md by omega)]

/-- `foRNul` with no hoisted table reads the starts `blockStarts` holds, as `foRBits_starts`. -/
theorem foRNul_starts (md pk : ByteArray) (i : Nat) :
    Column.foRNul md pk #[] i = Column.foRNul md pk (Column.blockStarts md) i := by
  have hs : (Column.blockStarts md).size = Column.nblk md + 1 := (Verify.blockStarts_fold md (Column.nblk md)).2.1
  unfold Column.foRNul
  by_cases h : i / Column.blk md ≤ Column.nblk md
  · simp [Verify.blockStarts_get md h, Verify.blockStarts_get md (Nat.le_refl _)]
  · simp [Verify.blockStarts_get md (Nat.le_refl _), Array.getElem?_eq_none (show (Column.blockStarts md).size ≤ i / Column.blk md by omega)]

/-- A whole-column reader's hoisted starts change no element: `Arr.getWith` at `Enc.starts` is `Arr.get`. -/
theorem Arr.getWith_starts {t : QAtomicType} {n : USize} (x : Arr t n) (i : Fin n.toNat) :
    x.getWith x.enc.starts i = x.get i := by
  unfold Arr.get Arr.getWith
  cases t <;> (try rfl) <;> (
    simp only [Enc.get]; cases hc : x.enc <;> simp [Enc.starts, foRBits_starts])

theorem Opt.getWith_starts {t : QAtomicType} {n : USize} (x : Opt t n) (i : Fin n.toNat) :
    x.getWith x.enc.starts i = x.get i := by
  unfold Opt.get Opt.getWith Opt.isNulWith
  cases hc : x.enc with
  | foR md pk =>
    simp only [Enc.starts, foRNul_starts]
    split
    · rfl
    · refine congrArg some ?_
      cases t <;> simp [Arr.getWith, Enc.get, hc, foRBits_starts]
  | pos => simp [Enc.starts]

/-- Under `wf`, a long `foR` column's element `i` is its `foRBits` decode, read as a long. -/
theorem Arr.get_long_foR {m : USize} (x : Arr .i64 m) {md pk : ByteArray} (hc : x.enc = .foR md pk)
    (i : Fin m.toNat) : x.get i = (Column.foRBits md pk (Column.blockStarts md) i.1).toInt64 := by
  rw [Arr.get_ne x i (by decide), ← foRBits_starts]
  simp only [Enc.get, if_pos i.2, hc, QAtomicType.width]; rfl

/-- **The kernels' words are the elements**: element `i` of a long `foR` column is word `i` of `Enc.raw`, the word every
kernel reads (`foRWords`) and `Verify.wordsFoR_closed` says a kernel's answer reads back as, read as a long. -/
theorem Arr.get_raw_foR {m : USize} (x : Arr .i64 m) {md pk : ByteArray} (hc : x.enc = .foR md pk) (i : Fin m.toNat) :
    x.get i = ((Enc.raw .i64 m x.enc)[i.1]?.getD 0).toInt64 := by
  rw [Arr.get_long_foR x hc, hc, Verify.raw_foR .i64 8 rfl (by decide)]
  simp [i.2]

section
open Kernel Verify

/-- `atomOfBits` read back at `t` is `ofBits`: the run reads' element is `get`'s. -/
theorem ofBits_atomOfBits {t : QAtomicType} (a : UInt64) (hg : t ≠ .general) :
    (Dep.Carrier.of? t (Column.atomOfBits t a hg) : Option (El t)).getD default = t.ofBits a := by
  cases t <;> first | exact absurd rfl hg | rfl

/-- Word `k` of a `foR` column decoded at 8 bytes is its raw 64-bit word. -/
theorem bitsAt_decode {md pk : ByteArray} {m : USize} {k : Nat} (hk : k < m.toNat) :
    Column.bitsAt (Coc.decode (USize.ofNat32 8 (by decide)) (.foR md pk) m) (8 * k) 8 =
      (Enc.raw .i64 m (.foR md pk))[k]?.getD 0 := by
  have h8 : (USize.ofNat32 8 (by decide)).toNat = 8 := rfl
  simp only [Coc.decode, Coc.elems, h8]
  obtain ⟨-, -, hg⟩ := foldl_pushBits (fun v => v) 8 (by decide)
    ((List.range m.toNat).map (Column.foRBits md pk (Column.blockStarts md))) .empty
  have := hg k (by simp [hk])
  simp only [ByteArray.size_empty, Nat.zero_add] at this
  rw [this, raw_foR .i64 8 rfl (by decide)]
  simp [hk]

/-- A flag word of `foRNuls` is `0` or `1`. -/
theorem foRNuls_bit (m : USize) (e : Enc) {i : Nat} (hi : i < m.toNat) :
    (foRNuls m e)[i]? = some (if (foRNuls m e)[i]?.getD 0 != 0 then 1 else 0) := by
  cases e <;> simp only [foRNuls, Array.getElem?_map, Array.getElem?_range, Array.getElem?_replicate, hi, if_true,
    Option.map_some, Option.getD_some] <;> (try split) <;> simp_all

/-- A kernel's answer reads back its word at each row its null bitmap leaves unflagged; a flagged row's raw word is
its block's top residual, not `ws[k]`. -/
theorem raw_wordsFoR_of_bit (ws : Array UInt64) (nul : ByteArray) {m : USize} (hws : ws.size = m.toNat) (k : Nat)
    (hk : k < ws.size) (hnk : Column.bitAt nul k = false) : (Enc.raw .i64 m (wordsFoR ws nul))[k]? = some ws[k] := by
  obtain ⟨md, pk, hE⟩ : ∃ md pk, wordsFoR ws nul = .foR md pk := ⟨_, _, rfl⟩
  have h := (wordsFoR_nul ws nul hws.symm).2.2.1 md pk hE k hk
  rw [hnk, if_neg Bool.false_ne_true] at h
  unfold Column.foROpt at h; split at h; · cases h
  rw [hE, raw_foR .i64 8 rfl (by decide)]
  simp only [Array.getElem?_map, Array.getElem?_range, show k < m.toNat by omega, if_true, Option.map_some,
    Nat.reduceMul, Option.some.inj h, ofNat_toNat_mod64]

/-- `Enc.row` answers row `i`: the one-row column carries row `i`'s null flag, and off a null its word is row `i`'s. -/
theorem Enc.row_ok {t : QAtomicType} {n : USize} {e g : Enc} {i : Nat} {w : UInt64} (hw : Enc.WF t n e)
    (hi : i < n.toNat) (h : e.row n i = .ok (g, w)) :
    (foRNuls 1 g)[0]? = (foRNuls n e)[i]? ∧ ((foRNuls n e)[i]? = some 0 → (Enc.raw .i64 n e)[i]? = some w) := by
  simp only [Enc.row, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i o ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  have hix : Coc.encode (USize.ofNat32 8 (by decide)) (Column.pushBits .empty i.toUInt64 8) =
    wordsFoR #[i.toUInt64] := rfl
  rw [hix] at ho
  obtain ⟨-, hes, -, ho'⟩ := raw_kgather 1 _ n e o ho
  rw [(wordsFoR_closed #[i.toUInt64] (n := 1) (by simp)).2.1] at ho'
  have h64 : i < 2 ^ 64 := by
    have := USize.toNat_lt_two_pow_numBits n
    rcases System.Platform.numBits_eq with h | h <;> rw [h] at this <;> omega
  have hit : i.toUInt64.toNat = i := by simp [Nat.toUInt64, Nat.mod_eq_of_lt h64]
  simp only [List.map_toArray, List.map_cons, List.map_nil, hit] at ho'
  generalize hws : #[(Enc.raw .i64 n e)[i]?.getD 0] = ws at ho'
  generalize hnul : (if hasNul e then nulMap #[(foRNuls n e)[i]?.getD 0] else .empty) = nul at ho'
  have hf : (foRNuls 1 o)[0]? = (foRNuls n e)[i]? := by
    rw [ho', foRNuls_wordsFoR ws nul (by rw [← hws]; simp) 0 (by rw [← hws]; simp)]
    cases hN : hasNul e
    · rw [foRNuls_plain hw hN hi]; simp [← hnul, hN, bitAt_empty]
    · rw [foRNuls_bit n e hi]; simp only [← hnul, hN, if_true]
      unfold nulMap
      rw [bitAt_packOf _ _ 0 (by simp)]
      simp
  refine ⟨hf, fun h0 => ?_⟩
  have hbit : Column.bitAt nul 0 = false := by
    have h1 := foRNuls_wordsFoR ws nul (n := 1) (by rw [← hws]; simp) 0 (by rw [← hws]; simp)
    rw [← ho', hf, h0] at h1
    cases hb' : Column.bitAt nul 0 <;> simp_all
  have hr := raw_wordsFoR_of_bit ws nul (m := 1) (by rw [← hws]; simp) 0 (by rw [← hws]; simp) hbit
  obtain ⟨md, pk, hE⟩ : ∃ md pk, wordsFoR ws nul = .foR md pk := ⟨_, _, rfl⟩
  rw [← ho'] at hr hE
  subst hE
  have hd := bitsAt_decode (md := md) (pk := pk) (m := 1) (k := 0) (by simp)
  rw [Nat.mul_zero, hr] at hd
  rw [hd]; subst hws
  have : i < (Enc.raw .i64 n e).size := by rw [hes]; exact hi
  simp [Array.getElem?_eq_getElem this]

/-- `kscan .null` with no segment writes each row's null flag: its boolean answer is `foRNuls`. -/
theorem kscan_null_raw {s : QAtomicType} {n : USize} {e : Enc} {r : Enc × Option UInt64}
    (h : kscan .null false s .u1 n none [(n, e)] = .ok r) : r.1.raw .u1 n = foRNuls n e := by
  obtain ⟨g, hg, -, c', cs', ⟨e₀, es₀, ws', he, hm, hc⟩, out₀, out, hos₀, hp, hv, -, hrow⟩ :=
    raw_kscanChain .null false s .u1 1 rfl n none [(n, e)] [] [] r (by simp [kscanStream]) (.inl rfl) h
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨w', rfl⟩ : ∃ w', ws' = [w'] := by
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at hm
    repeat' split at hm
    all_goals simp_all
    all_goals exact ⟨_, hm.symm⟩
  simp only [if_true, List.drop_succ_cons, List.drop_zero, List.cons.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [segAll, Except.ok.injEq] at hg
  subst hg
  have hout : out = out₀ := by
    rw [chainAll_nil] at hp
    exact (Except.ok.inj hp).symm
  subst hout
  simp only [Bool.false_eq_true, if_false, if_true, List.map_nil, List.foldlM_nil, pure, Except.pure] at hv hrow
  rw [hv]
  apply Array.ext (by simp [hos₀, foRNuls_size])
  intro i hi hi₂
  simp only [Array.size_map] at hi
  have hr := Except.ok.inj (hrow i hi)
  have hb := foRNuls_bit n e (show i < n.toNat by omega)
  simp only [Array.getElem?_replicate, show i < n.toNat by omega, if_true, Option.getD_some,
    show (1 : UInt64) ≠ 0 by decide, and_false, if_false, Array.getElem?_eq_getElem hi₂] at hr hb
  simp only [Array.getElem_map, ← hr]
  rw [Option.some.inj hb]; split <;> decide

/-- **The fill of a boolean column from its own `1`s is `0` only where the column is**: `kscan .first` with `seg := m`
and `es := [(n, m)]` carries the previous row where `m` is `0` and reads `m`'s `1` elsewhere, so a last row of `0`, or
no row, leaves every row of `m` at `0`. The one-kernel test that a boolean column is all `0`. -/
theorem kscan_fill_zero {n : USize} {m : Enc} {r : Enc × Option UInt64}
    (h : kscan .first false .u1 .u1 n (some m) [(n, m)] = .ok r) (h0 : r.2 = none ∨ r.2 = some 0) (i : Nat) :
    (m.raw .u1 n)[i]?.getD 0 = 0 := by
  obtain ⟨g, hg, -, c', cs', ⟨e₀, es₀, ws', he, hm, hc⟩, out₀, out, hos₀, hp, -, hr2, hrow⟩ :=
    raw_kscanChain .first false .u1 .u1 _ rfl n (some m) [(n, m)] [] [] r (by simp [kscanStream]) (.inl rfl) h
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [segAll, rawAll] at hg
  split at hg
  · rename_i hgs
    cases hg
    simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, rawAll, hgs, if_true, chainAll_nil,
      bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hm
    subst hm
    simp only [if_neg (by decide : Op.first ≠ .null), List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [chainAll_nil] at hp
    cases hp
    simp only [Bool.false_eq_true, if_false, List.map_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq]
      at hrow
    have hb : ∀ j : Nat, (m.raw .u1 n)[j]?.getD 0 < 2 := by
      intro j
      cases m <;> simp only [Enc.raw] <;> try simp
      simp only [Array.getElem?_range]
      split <;> simp [UInt64.lt_iff_toNat_lt] <;> omega
    have key : ∀ k (hk : k < out₀.size), out₀[k] < 2 ∧ (out₀[k] = 0 → ∀ j ≤ k, (m.raw .u1 n)[j]?.getD 0 = 0) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hr := hrow 0 hk
        simp only [Nat.lt_irrefl, false_and, if_false] at hr
        rw [← hr]
        exact ⟨hb 0, fun h0 j hj => by rw [Nat.le_zero.1 hj]; exact h0⟩
      | succ k ih =>
        intro hk
        have hr := hrow (k + 1) hk
        obtain ⟨ihb, ihz⟩ := ih (by omega)
        simp only [Nat.succ_pos, true_and, Nat.add_sub_cancel,
          Array.getElem?_eq_getElem (show k < out₀.size by omega), Option.getD_some] at hr
        split at hr
        · rename_i hz
          rw [← hr]
          refine ⟨ihb, fun h0 j hj => ?_⟩
          rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · exact ihz h0 j (by omega)
          · exact hz
        · rename_i hz
          rw [← hr]
          exact ⟨hb (k + 1), fun h0 => absurd h0 hz⟩
    rcases Nat.lt_or_ge i n.toNat with hi | hi
    · have hpos : 0 < out₀.size := by omega
      have hl := key (out₀.size - 1) (by omega)
      have hlast : out₀[out₀.size - 1] = 0 := by
        rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)] at hr2
        rcases h0 with h0 | h0 <;> rw [h0] at hr2
        · cases hr2
        · simp only [Option.map_some, if_true, Option.some.injEq] at hr2
          have := congrArg UInt64.toNat hr2
          have h2 := UInt64.lt_iff_toNat_lt.1 hl.1
          simp at this h2
          apply UInt64.toNat_inj.1
          simp only [UInt64.toNat_zero]
          omega
      exact hl.2 hlast i (by omega)
    · have : (m.raw .u1 n).size ≤ i := by omega
      simp [Array.getElem?_eq_none this]
  · cases hg

/-- **No null where the fill of the null mask ends at `0`**: `nulMask`'s rows are the flags `foRNuls`
(`kscan_null_raw`), all `0` by `kscan_fill_zero`, and a column with no row flagged has no flagged block (`hasNul_flags`). -/
theorem Opt.hasNul_of_fill {t : QAtomicType} {n : USize} {x : Opt t n} {m : Arr .u1 n} {r : Enc × Option UInt64}
    (hm : x.nulMask = .ok m) (h : kscan .first false .u1 .u1 n (some m.1) [(n, m.1)] = .ok r)
    (h0 : r.2 = none ∨ r.2 = some 0) : hasNul x.enc = false := by
  have hz := kscan_fill_zero h h0
  unfold Opt.nulMask at hm
  split at hm
  · rename_i r' hk
    cases hm
    rw [kscan_null_raw hk] at hz
    rw [hasNul_flags x.wf, Bool.eq_false_iff]
    simp only [ne_eq, Array.any_eq_true, bne_iff_ne, not_exists]
    intro i hi
    have := hz i
    rw [Array.getElem?_eq_getElem hi, Option.getD_some] at this
    exact fun h => h this
  · cases hm

/-- `x` as a column with no null, on the same encoding (`inl°`): its `nulMask` filled forward from its own `1`s
(`kscan_fill_zero`) must end at `0`. The fill reads the mask as its own segment marks, since a one-segment fold's zero
column (`colConst`) is built above this module, and costs one kernel less. -/
def Opt.toArr {t : QAtomicType} {n : USize} (x : Opt t n) (what : String) : Except String (Arr t n) :=
  match hm : x.nulMask with
  | .error s => .error s
  | .ok m =>
    match h : kscan .first false .u1 .u1 n (some m.1) [(n, m.1)] with
    | .error s => .error s
    | .ok r =>
      if h0 : r.2 = none ∨ r.2 = some 0 then .ok ⟨x.1, x.2, Opt.hasNul_of_fill hm h h0⟩
      else .error s!"{what}: a column holding a null, and its type has none"

/-- `toArr` keeps the encoding: its answer is `x` again as a nullable column. -/
theorem Opt.ofArr_toArr {t : QAtomicType} {n : USize} {x : Opt t n} {w : String} {y : Arr t n}
    (h : x.toArr w = .ok y) : Opt.ofArr y = x := by
  unfold Opt.toArr at h
  repeat' split at h
  all_goals first | cases h | skip
  rfl

/-- **An element is the atom of its word**: in a column every kernel reads (`foR`, or `pos` at `i64`), element `i` is
`Carrier.of?` of the atom its raw word `a` reads as (`atomOfBits`), and at `u1` that word is below `2`. Stated on the
payload `e` at a row `foRNuls` flags as no null, so it serves `Arr` (no null anywhere) and `Opt` (off its nulls). -/
theorem Enc.get_raw_atom {t : QAtomicType} {n : USize} {e : Enc} (hw : Enc.WF t n e)
    (hg : t ≠ .general) (i : Fin n.toNat) (h0 : (foRNuls n e)[i.1]? = some 0) :
    ∃ a, (Enc.raw .i64 n e)[i.1]? = some a ∧ (t = .u1 → a < 2) ∧
      ((Enc.get t n e i).bind fun a => (Dep.Carrier.of? t a : Option (El t))).getD default =
        (Dep.Carrier.of? t (Column.atomOfBits t a hg) : Option (El t)).getD default := by
  cases e with
  | foR md pk =>
    have hnul : Column.foRNul md pk (Column.blockStarts md) i = false := by simpa [foRNuls, i.2] using h0
    refine ⟨Column.foRBits md pk (Column.blockStarts md) i, by simp only [raw_foR .i64 8 rfl
      (by decide : QAtomicType.i64 ≠ .u1), Array.getElem?_map, Array.getElem?_range, i.2, if_true, Option.map_some,
      Nat.reduceMul, ofNat_toNat_mod64], fun hu => by
        subst hu; simp only [Enc.WF] at hw
        exact UInt64.lt_iff_toNat_lt.2 (hw.2.1 trivial i i.2 _ (by simp [Column.foROpt, hnul])), ?_⟩
    cases t <;> first | exact absurd rfl hg |
      simp only [Enc.get, if_pos i.2, QAtomicType.width, foRBits_starts, Option.bind_some]
  | pos =>
    cases t <;> simp only [Enc.WF] at hw
    exact ⟨UInt64.ofNat i.1, by simp [Enc.raw, i.2], fun h => absurd h (by decide),
      by simp [Enc.get, i.2, Column.atomOfBits]⟩

/-- `Enc.get_raw_atom` at an `Arr`, whose every row is no null (`foRNuls_plain`). -/
theorem Arr.get_raw_atom {t : QAtomicType} {n : USize} (x : Arr t n)
    (hg : t ≠ .general) (i : Fin n.toNat) : ∃ a, (Enc.raw .i64 n x.enc)[i.1]? = some a ∧ (t = .u1 → a < 2) ∧
      x.get i = (Dep.Carrier.of? t (Column.atomOfBits t a hg)).getD default := by
  rw [Arr.get_ne x i hg]; exact Enc.get_raw_atom x.wf hg i (foRNuls_plain x.wf x.plain i.2)

/-- **`Opt.isNul` is the flag `foRNuls` moves**: row `i` is no null exactly where its flag word is `0`; `isNul`'s `#[]`
and the kernels' `blockStarts` are one decode (`blockStarts_get`), as in `foRBits_starts`. -/
theorem Opt.isNul_eq_false {t : QAtomicType} {n : USize} (x : Opt t n) (i : Fin n.toNat) :
    x.isNul i = false ↔ (foRNuls n x.enc)[i.1]? = some 0 := by
  have hw := x.wf
  unfold Opt.isNul Opt.isNulWith
  cases hc : x.enc with
  | foR md pk =>
    rw [hc] at hw; simp only [Enc.WF] at hw
    have hs := foRNul_starts md pk i
    simp only [hs, foRNuls, Array.getElem?_map, Array.getElem?_range, i.2, if_true, Option.map_some]
    cases Column.foRNul md pk (Column.blockStarts md) i <;> simp
  | _ => simp [foRNuls, i.2]

/-- **The run read is `get`** (plan D2): where `kgather` takes the layout, `read` answers `get`'s element. -/
theorem Arr.read_sound {t : QAtomicType} {n : USize} (x : Arr t n) (i : Fin n.toNat) {v : El t}
    (h : x.read i = .ok v) : v = x.get i := by
  cases hr : x.enc.row n i with
  | error s => simp [Arr.read, hr, Functor.map, Except.map] at h
  | ok gw =>
    obtain ⟨g, w⟩ := gw
    simp only [Arr.read, hr, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    by_cases hg : t = .general
    · subst hg; rfl
    obtain ⟨a, ha, -, hga⟩ := Arr.get_raw_atom x hg i
    rw [(Enc.row_ok x.wf i.2 hr).2 (foRNuls_plain x.wf x.plain i.2)] at ha
    cases ha
    rw [hga, ofBits_atomOfBits]

/-- **The run read is `get`**, null included: the gathered row's flag is row `i`'s (`Enc.row_ok`, `kscan_null_raw`). -/
theorem Opt.read_sound {t : QAtomicType} {n : USize} (x : Opt t n) (i : Fin n.toNat) {v : Option (El t)}
    (h : x.read i = .ok v) : v = x.get i := by
  unfold Opt.read at h
  cases hr : x.enc.row n i with
  | error s => simp [hr, bind, Except.bind] at h
  | ok gw =>
    obtain ⟨g, w⟩ := gw
    cases hk : kscan .null false .i64 .u1 1 none [(1, g)] with
    | error s => simp [hr, hk, bind, Except.bind] at h
    | ok r =>
      simp only [hr, hk, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hf, hwd⟩ := Enc.row_ok x.wf i.2 hr
      have h2 := kscan_last (w := 1) rfl (by simp [kscanStream]) (.inl rfl) hk
      rw [kscan_null_raw hk] at h2
      simp only [Bool.false_eq_true, if_false, show (1 : USize).toNat - 1 = 0 by simp] at h2
      rw [h2, hf, Opt.get_eq]
      have hb := foRNuls_bit n x.enc i.2
      cases hc : ((foRNuls n x.enc)[i.1]?.getD 0 != 0) <;> rw [hc] at hb
      · rw [(Opt.isNul_eq_false x i).2 hb, hb]
        by_cases hg : t = .general
        · subst hg; rfl
        obtain ⟨a, ha, -, hga⟩ := Enc.get_raw_atom x.wf hg i hb
        rw [hwd hb] at ha
        cases ha
        cases t <;> first | exact absurd rfl hg | exact congrArg some (hga.trans (ofBits_atomOfBits _ hg)).symm
      · have hn : x.isNul i = true := by
          cases h' : x.isNul i
          · rw [(Opt.isNul_eq_false x i).1 h'] at hb; cases hb
          · rfl
        rw [hn, hb]; rfl

/-- Row `i` of `nulMask` is `isNul i` (plan R4). -/
theorem Opt.nulMask_get {t : QAtomicType} {n : USize} (x : Opt t n) {m : Arr .u1 n} (h : x.nulMask = .ok m)
    (i : Fin n.toNat) : m.get i = x.isNul i := by
  unfold Opt.nulMask at h
  split at h
  · rename_i r hk
    cases h
    obtain ⟨a, ha, ha2, hga⟩ := Arr.get_raw_atom ⟨r.1, (kscan_closed (fun h => by simp [kscanStream] at h)
      (.inl rfl) hk).2⟩ (by decide) i
    have hu := kscan_null_raw hk
    have hw := (kscan_closed (fun h => by simp [kscanStream] at h) (.inl rfl) hk).2.1
    have ha1 := ha2 rfl
    -- a boolean word below 2 reads the same at `u1` and at `i64`
    have key : ∀ e : Enc, Enc.WF .u1 n e → (Enc.raw .i64 n e)[i.1]? = some a → (Enc.raw .u1 n e)[i.1]? = some a := by
      intro e hw ha
      cases e with
      | pos => simp [Enc.WF] at hw
      | foR md pk =>
        simp only [raw_foR .i64 8 rfl (by decide), Array.getElem?_map, Array.getElem?_range, i.2,
          if_true, Option.map_some, Nat.reduceMul, ofNat_toNat_mod64, Option.some.injEq] at ha
        simp only [Enc.raw, Array.getElem?_map, Array.getElem?_range, i.2, if_true, Option.map_some, ← ha]
        rw [Nat.mod_eq_of_lt (by rw [ha]; exact UInt64.lt_iff_toNat_lt.1 ha1)]
        simp
    have hm : (foRNuls n x.enc)[i.1]? = some a := by rw [← hu]; exact key r.1 hw ha
    rw [hga, ofBits_atomOfBits]
    cases hn : x.isNul i
    · rw [(Opt.isNul_eq_false x i).1 hn] at hm; cases hm; rfl
    · have : a ≠ 0 := fun h0 => by subst h0; rw [(Opt.isNul_eq_false x i).2 hm] at hn; cases hn
      simp [QAtomicType.ofBits, this]
  · cases h

end

/-- A column of `n` rows of the fixed-width type `t` from the dense payload `b`, `w` bytes a row: `Coc.encode` at `w`,
    so the column is `foR` where it is produced (decision M), a float's stored bits included. Every type with a width
    but `u1`, whose bits `Arr.bools` lays out. A literal is packed and encoded here once; an old kernel's dense answer is
    encoded here at its exit, which goes with the old layer (W5). -/
@[run_legacy]
def Arr.ofBytes (t : QAtomicType) {n : USize} (b : ByteArray) (h : b.size = t.width.getD 0 * n.toNat)
    (hu : t ≠ .u1 ∧ t.width.isSome := by decide) : Arr t n :=
  Arr.mk (Kernel.Coc.encode (t.width.getD 0).toUSize b) (foRBytes_wf t hu b h)
    (encode_plain _ (by cases t <;> simp [QAtomicType.width] at hu ⊢) b)



/-- The column of `t` holding the stored words `f` at the positions `0 … n-1`, each cut to `t`'s width (a float is its
    bits, `-0.0` and a NaN's payload included), packed by Lean with no kernel: `Arr.ofBytes` of the packing. -/
def Arr.ofFn (t : QAtomicType) (n : USize) (f : Fin n.toNat → UInt64) (hu : t ≠ .u1 ∧ t.width.isSome := by decide) :
    Arr t n :=
  Arr.ofBytes t ((List.ofFn f).foldl (fun b x => Column.pushBits b x (t.width.getD 0)) .empty) (by
    have h := (Verify.foldl_pushBits (fun x : UInt64 => x) (t.width.getD 0)
      (by cases t <;> simp [QAtomicType.width] at hu ⊢) (List.ofFn f) .empty).1
    rw [h]; simp) hu


/-- Reading a word as a long loses nothing. -/
theorem toInt64_inj {x y : UInt64} (h : x.toInt64 = y.toInt64) : x = y := by
  simpa using congrArg Int64.toUInt64 h

/-- Under `Enc.WF`, a boolean payload's element `j` that is no null is bit `j` of the bitmap `boolBits` reads: such a
    `u1` `foR` element is `0` or `1`, so its low bit, which `bitsOfFoR` keeps, is whether it is nonzero. -/
theorem get_boolBits {n : USize} {e : Enc} (hw : Enc.WF .u1 n e) {b : ByteArray}
    (ht : Kernel.boolBits .u1 n e = some b) {j : Nat} (hj : j < n.toNat)
    (hnn : ∀ md pk, e = .foR md pk → Column.foRNul md pk (Column.blockStarts md) j = false) :
    Enc.get .u1 n e j = some (.u1 (Column.bitAt b j)) := by
  revert ht hw hnn
  cases e <;> simp only [Kernel.boolBits, Enc.WF, reduceCtorEq, false_implies, true_implies, implies_true, Option.some.injEq]
  · rename_i md pk
    rintro ⟨-, hl, hn, -⟩ rfl hnn
    have h2 := hl j hj (Column.foRBits md pk (Column.blockStarts md) j) (by simp [Column.foROpt, hnn md pk rfl])
    have hb : j < Column.blk md * Column.nblk md := Nat.lt_of_lt_of_le hj hn
    simp only [Enc.get, if_pos hj, QAtomicType.width, Kernel.bitsOfFoR, Verify.bitAt_packOf _ _ _ hj,
      foRBits_starts, decide_eq_true hb, Bool.true_and]
    generalize Column.foRBits md pk (Column.blockStarts md) j = v at h2
    rcases (show v.toNat = 0 ∨ v.toNat = 1 by omega) with h | h
    · obtain rfl : v = 0 := UInt64.toNat_inj.1 h; rfl
    · obtain rfl : v = 1 := UInt64.toNat_inj.1 h; rfl


/-- `Coc.bools` at a count `n` is a well formed boolean column of `n` rows: each element `0` or `1`
    (`foRBits_bools`), its blocks covering `n`, its `lg` the encoder's. -/
theorem wf_bools {n : USize} (p : Nat → Bool) :
    Enc.WF .u1 n (.foR (Kernel.Coc.bools n.toNat p).1 (Kernel.Coc.bools n.toNat p).2 : Enc) := by
  have h1 : USize.ofNat32 1 (by decide) = (1 : Nat).toUSize := USize.toNat_inj.mp (by
    rcases System.Platform.numBits_eq with h | h <;> simp)
  obtain ⟨hs, -⟩ := Verify.packIds_bytes 1 n.toNat (fun i => (p i).toNat) (by decide) (by decide)
  simp only [Nat.mul_one] at hs
  obtain ⟨hn, hk, -⟩ := Verify.nblk_encode Column.lgEnc (by decide) 1 (by decide) (by decide)
    (Column.packIds 8 n.toNat fun i => (p i).toNat) (patch := false)
  refine ⟨rfl, fun _ i hi v hv => ?_, ?_, ?_, ?_⟩
  · rw [(foRBits_bools _ _ hi).1] at hv; obtain rfl := Option.some.inj hv; cases p i <;> decide
  · rw [show Kernel.Coc.bools n.toNat p = _ from congrArg (fun w => Kernel.Coc.encodeAt Column.lgEnc w _ false) h1, hn, hk, hs]
    simp only [Nat.div_one, Nat.one_mul, Column.lgEnc, Nat.reducePow]; omega
  · rw [Kernel.Coc.bools, Column.lgOk, lgAt_encodeAt Column.lgEnc (by decide) (USize.ofNat32 1 (by decide)) (by simp)]; rfl
  · rw [show Kernel.Coc.bools n.toNat p = _ from congrArg (fun w => Kernel.Coc.encodeAt Column.lgEnc w _ false) h1]
    exact fun b hb h => absurd ((Verify.nulAt_encodeAt_empty Column.lgEnc (by decide) 1 (by decide) (by decide) _ b
      hb).symm.trans h) Bool.false_ne_true

/-- `wf_bools`'s column holds no null: `Coc.bools` passes the encoder no null bitmap. -/
theorem bools_plain (n : USize) (p : Nat → Bool) :
    Kernel.hasNul (.foR (Kernel.Coc.bools n.toNat p).1 (Kernel.Coc.bools n.toNat p).2) = false := by
  have h1 : USize.ofNat32 1 (by decide) = (1 : Nat).toUSize := USize.toNat_inj.mp (by
    rcases System.Platform.numBits_eq with h | h <;> simp)
  rw [show Kernel.Coc.bools n.toNat p = _ from congrArg (fun w => Kernel.Coc.encodeAt Column.lgEnc w _ false) h1]
  exact Verify.hasNul_of_nulAt (Verify.nulAt_encodeAt_empty Column.lgEnc (by decide) 1 (by decide) (by decide) _)

/-- **A boolean writer's column reads as its bitmap**: `boolBits` of `Coc.bools n` of a `packOf n f`'s bits is that
    `packOf`. Every writer's bitmap body (`member*Bitmap`) is a `packOf`, so this one read
    serves them all, and `get_boolBits` then reads the column's elements off the bitmap's `*_bitAt` lemma. -/
theorem boolBits_bools {n : USize} (f : Nat → Bool) :
    Kernel.boolBits .u1 n (.foR (Kernel.Coc.bools n.toNat (Column.bitAt (Kernel.packOf n.toNat f))).1
      (Kernel.Coc.bools n.toNat (Column.bitAt (Kernel.packOf n.toNat f))).2 : Enc) = some (Kernel.packOf n.toNat f) := by
  have hb := (wf_bools (n := n) (Column.bitAt (Kernel.packOf n.toNat f))).2.2.1
  have hf : ∀ i < n.toNat, Column.bitAt (Kernel.packOf n.toNat f) i = f i := fun i hi => Verify.bitAt_packOf _ _ _ hi
  generalize Column.bitAt (Kernel.packOf n.toNat f) = P at hb hf ⊢
  simp only [Kernel.boolBits, Kernel.bitsOfFoR, Option.some.injEq]
  -- `packOf` reads `f` only below `n`, where the column's element is `f`'s bit
  have e : ∀ g : Nat → Bool, Kernel.packOf n.toNat g = Kernel.packOf n.toNat fun i => decide (i < n.toNat) && g i :=
    fun g => by simp only [Kernel.packOf, Bool.and_self_left]
  rw [e, e f]; congr 1; funext i
  by_cases hi : i < n.toNat
  · simp only [hi, decide_true, Bool.true_and, (foRBits_bools _ _ hi).2, hf i hi, decide_eq_true (Nat.lt_of_lt_of_le hi hb)]
    cases f i <;> decide
  · simp [hi]

/-- **A boolean writer's column, bit by bit**: below `n`, the bitmap `boolBits` reads off `Coc.bools` of `n` rows is
    the predicate it encodes (`foRBits_bools`). Every writer's `*_bitAt` lemma states its predicate; this composes. -/
theorem bitAt_bools {N : Nat} {n : USize} (p : Nat → Bool) (hN : N = n.toNat) {i : Nat} (hi : i < n.toNat) :
    Column.bitAt (Kernel.bitsOfFoR (Kernel.Coc.bools N p).1 (Kernel.Coc.bools N p).2 n) i = p i := by
  subst hN
  have hb := Nat.lt_of_lt_of_le hi (wf_bools (n := n) p).2.2.1
  simp only [Kernel.bitsOfFoR, Verify.bitAt_packOf _ _ _ hi, (foRBits_bools _ _ hi).2, hb, decide_true, Bool.true_and]
  cases p i <;> decide

/-- **A bitmap kernel's answer, read back**: element `j < n` of the column `Coc.boolsOf n g` writes is bit `j` of
    `g` (`get_boolBits`, `bitAt_bools`). -/
theorem get_boolsOf {n : USize} (g : ByteArray) {j : Nat} (hj : j < n.toNat) :
    Enc.get .u1 n (.foR (Kernel.Coc.boolsOf n g).1 (Kernel.Coc.boolsOf n g).2 : Enc) j =
      some (.u1 (Column.bitAt g j)) := by
  show Enc.get .u1 n
    (.foR (Kernel.Coc.bools n.toNat (Column.bitAt g)).1 (Kernel.Coc.bools n.toNat (Column.bitAt g)).2) j = _
  refine (get_boolBits (wf_bools (Column.bitAt g)) rfl hj fun md pk he => ?_).trans (by rw [bitAt_bools _ rfl hj])
  injection he with h1 h2; subst h1 h2
  have ho := (foRBits_bools _ (Column.bitAt g) hj).1
  unfold Column.foROpt at ho; split at ho; · cases ho
  rename_i hf; simpa using hf

/-- The boolean column of the `n` booleans `p`, as every boolean writer lays it out (`Coc.bools`). -/
@[run_legacy]
def Arr.bools (n : USize) (p : Nat → Bool) : Arr .u1 n :=
  Arr.mk (.foR (Kernel.Coc.bools n.toNat p).1 (Kernel.Coc.bools n.toNat p).2) (wf_bools p) (bools_plain n p)

theorem Enc.blank_WF (t : QAtomicType) (n : USize) (h : t.width.isSome = true := by first | decide | assumption) :
    Enc.WF t n (Enc.blank t n) := by
  cases t
  case u1 => exact wf_bools fun _ => false
  case general => simp [QAtomicType.width] at h
  -- every fixed-width type: `blank` is `ofBytes` of `n` zero elements
  all_goals exact foRBytes_wf _ (by decide) _ ((Array.size_replicate).trans (Nat.mul_comm _ _))

theorem Enc.blank_plain (t : QAtomicType) (n : USize) (h : t.width.isSome = true := by first | decide | assumption) :
    Kernel.hasNul (Enc.blank t n) = false := by
  cases t
  case u1 => exact bools_plain n fun _ => false
  case general => simp [QAtomicType.width] at h
  all_goals (simp only [Enc.blank, QAtomicType.width]; exact encode_plain _ (by decide) _)

namespace Column
open Enc


end Column


/-- A polynomial functor of one position `X`: `1 | const A | X | F+F | F×F`, over objects `O` (`Obj`; the elaborator's
    `OTy`, whose objects may still be variables). Parametric in `O` so that `Obj.fix` holds a `PF Obj` (a nested
    inductive) and the elaborator reads the same grammar. The index says whether `F` has a row with no `X` (`fix F` is
    non-empty exactly then, so `Obj.dflt` has a value of every type): a variable with the equation as a field, since a
    computed index breaks `cases`. -/
inductive Lang.PF (O : Type) : Bool → Type where
  | one : Lang.PF O true
  | const (A : O) : Lang.PF O true
  | X (i : Nat) : Lang.PF O false
  | sum {a b c : Bool} (F : Lang.PF O a) (G : Lang.PF O b) (h : c = (a || b)) : Lang.PF O c
  | prod {a b c : Bool} (F : Lang.PF O a) (G : Lang.PF O b) (h : c = (a && b)) : Lang.PF O c

/-- `deriving BEq` refuses the indexed type, so the one comparison is written out. -/
def Lang.PF.beq {O : Type} [BEq O] : {a b : Bool} → Lang.PF O a → Lang.PF O b → Bool
  | _, _, .one, .one => true
  | _, _, .const A, .const B => A == B
  | _, _, .X i, .X j => i == j
  | _, _, .sum f g _, .sum f' g' _ => f.beq f' && g.beq g'
  | _, _, .prod f g _, .prod f' g' _ => f.beq f' && g.beq g'
  | _, _, _, _ => false

/-- A side of a relation: an atomic type, a product of sides, an array of a side, a sum, `1`, or the initial algebra
    `fix F` of a polynomial functor. A tree, so `Vals (.atom t)` is `Arr t` itself and every one-column path is
    unchanged. A `arr b` element is an ARRAY of `b`: its order and multiplicity are part of the value. -/
inductive Obj
  | atom (t : QAtomicType)
  | prod (a b : Obj)
  | arr (b : Obj)
  | sum (a b : Obj)
  /-- The unit (terminal) object `1`: one value, so a side of it stores nothing. -/
  | one
  /-- `fix F = μX. F(X)` (architecture §8.2 P1 = U): an element is the preorder rows of one tree (`Obj.El`). -/
  | fix (F : Lang.PF Obj true)
  /-- The finite power object `P(b)` (`doc/set-type.zh.typ`): an element is a set of `b`, stored as the ascending
      array of its members, the columns of `arr b`. -/
  | set (b : Obj)
  /-- A non-empty list of `b`, stored in the columns of `arr b`. -/
  | nonEmpty (b : Obj)

instance : Coe QAtomicType Obj := ⟨.atom⟩

/-- The atom the verbs name, so `.long` reads the same at `Obj` as at `QAtomicType`. -/
@[match_pattern, reducible] def Obj.long : Obj := .atom .i64
/-- The nullable `1+X` (owner decision 2026-11-22): the null is `inl ()`, so the sum order `inl < inr` puts it first,
    q's order, with no case of its own. Every site that builds or recognises a nullable side names it through this. -/
@[match_pattern, reducible] def Obj.opt (x : Obj) : Obj := .sum .one x

/-- `l` read with `k` subtrees owed: the count still owed at the end, `none` if a row comes when none is owed. `ar`
    gives a row's number of `X` places (`PF.Sh`). -/
def treeNeed {S : Type} (ar : S → Nat) : Nat → List S → Option Nat
  | k, [] => some k
  | 0, _ :: _ => none
  | k + 1, s :: l => treeNeed ar (k + ar s) l

/-- The rows `l` are the preorder of exactly one tree: owed 1 at the start, 0 exactly at the last row. -/
def TreeOK {S : Type} (ar : S → Nat) (l : List S) : Prop := treeNeed ar 1 l = some 0

instance {S : Type} (ar : S → Nat) (l : List S) : Decidable (TreeOK ar l) := inferInstanceAs (Decidable (_ = _))

theorem treeNeed_append {S : Type} (ar : S → Nat) : ∀ (l r : List S) (k : Nat),
    treeNeed ar k (l ++ r) = (treeNeed ar k l).bind (treeNeed ar · r)
  | [], r, k => by simp [treeNeed]
  | s :: l, r, 0 => by simp [treeNeed]
  | s :: l, r, k + 1 => by simp [treeNeed, treeNeed_append ar l r]

/-- Owing `j` more subtrees at the start leaves `j` more owed at the end. -/
theorem treeNeed_shift {S : Type} (ar : S → Nat) (j : Nat) :
    ∀ (l : List S) (k m : Nat), treeNeed ar k l = some m → treeNeed ar (k + j) l = some (m + j)
  | [], k, m, h => by simp [treeNeed] at h ⊢; omega
  | s :: l, 0, m, h => by simp [treeNeed] at h
  | s :: l, k + 1, m, h => by
    have := treeNeed_shift ar j l (k + ar s) m (by simpa [treeNeed] using h)
    rw [show k + 1 + j = (k + j) + 1 by omega]; simp only [treeNeed]
    rwa [show k + j + ar s = k + ar s + j by omega]

/-- A prefix of the rows that is itself `k` trees is all of it: the decomposition into trees is unique. -/
theorem treeNeed_prefix {S : Type} (ar : S → Nat) : ∀ (l l' r r' : List S) (k : Nat),
    l ++ r = l' ++ r' → treeNeed ar k l = some 0 → treeNeed ar k l' = some 0 → l = l'
  | [], [], _, _, _, _, _, _ => rfl
  | [], s :: l', _, _, k, _, h, h' => by
    cases k with
    | zero => simp [treeNeed] at h'
    | succ k => simp [treeNeed] at h
  | s :: l, [], _, _, k, _, h, h' => by
    cases k with
    | zero => simp [treeNeed] at h
    | succ k => simp [treeNeed] at h'
  | s :: l, s' :: l', r, r', k, e, h, h' => by
    cases k with
    | zero => simp [treeNeed] at h
    | succ k =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      rw [treeNeed_prefix ar l l' r r' (k + ar s) e (by simpa [treeNeed] using h) (by simpa [treeNeed] using h')]

/-- `k` trees, concatenated, owe nothing after `k` owed. -/
theorem treeNeed_flatten {S : Type} (ar : S → Nat) :
    ∀ ts : List (List S), (∀ t ∈ ts, TreeOK ar t) → treeNeed ar ts.length ts.flatten = some 0
  | [], _ => rfl
  | t :: ts, h => by
    have e := treeNeed_shift ar ts.length t 1 0 (h t (by simp))
    rw [List.length_cons, List.flatten_cons, treeNeed_append, show ts.length + 1 = 1 + ts.length by omega, e]
    simpa using treeNeed_flatten ar ts fun t' ht => h t' (by simp [ht])

/-- Rows that clear `k` owed trees are exactly the concatenation of `k` trees. -/
theorem treeNeed_split {S : Type} (ar : S → Nat) : ∀ (l : List S) (k : Nat), treeNeed ar k l = some 0 →
    ∃ ts : List (List S), ts.length = k ∧ l = ts.flatten ∧ ∀ t ∈ ts, TreeOK ar t
  | [], k, h => by
    have : k = 0 := by simpa [treeNeed] using h
    subst this; exact ⟨[], rfl, rfl, by simp⟩
  | s :: l, 0, h => by simp [treeNeed] at h
  | s :: l, k + 1, h => by
    obtain ⟨ts, hl, rfl, hok⟩ := treeNeed_split ar l (k + ar s) (by simpa [treeNeed] using h)
    have hc : (ts.take (ar s)).length = ar s := by simp [List.length_take, hl]
    refine ⟨(s :: (ts.take (ar s)).flatten) :: ts.drop (ar s), by simp [hl], ?_, ?_⟩
    · rw [List.flatten_cons, List.cons_append, ← List.flatten_append, List.take_append_drop]
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · have := treeNeed_flatten ar (ts.take (ar s)) fun t ht => hok t (List.mem_of_mem_take ht)
        rw [hc] at this
        show treeNeed ar (0 + ar s) _ = some 0
        simpa using this
      · exact hok t (List.mem_of_mem_drop ht)

/-- A fixed-width atom's key: the order code `kasc` sorts by (`ascOrd`) of its stored bits (`Column.bitsOf`), one to
    one on those bits (`ordCode_inj`), so a float's NaNs and zeros are as many keys as bit patterns (PLAN decision G). -/
def atomKey (a : QAtom) : List Nat := match Kernel.ascOrd a.type with
  | some f => [(f (Column.bitsOf a)).toNat]
  | none => []

/-- The key of an atom of `t` (`atomKey`), for the scaffold `Obj.ElK`, which cannot name `Obj.key`. -/
def atomKeyAt : (t : QAtomicType) → Carrier t → List Nat
  | .u1, x => atomKey (.u1 x)
  | .u8, x => atomKey (.u8 x)
  | .char, x => atomKey (.char x)
  | .i8, x => atomKey (.i8 x)
  | .i16, x => atomKey (.i16 x)
  | .i32, x => atomKey (.i32 x)
  | .date, x => atomKey (.date x)
  | .i64, x => atomKey (.i64 x)
  | .datetime, x => atomKey (.datetime x)
  | .f32, x => atomKey (.f32 x)
  | .f64, x => atomKey (.f64 x)
  | .sym, x => atomKey (.sym x)
  | .general, _ => []

/-- A carrier with its key. -/
abbrev KT := (T : Type) × (T → List Nat)

/-- The order of the keyed carrier `p`, read at a type `T` that is `p`'s carrier: how `Obj.El (.set b)` names `b`'s
    order before `Obj.key` exists (`Obj.ordVia_iff`). -/
def ordVia (p : KT) (T : Type) (x y : T) : Prop := ∃ h : T = p.1, p.2 (cast h x) < p.2 (cast h y)

mutual
/-- The El-free scaffold: each object's carrier with its key in one recursion (no type here names `Obj.El`), only the
    source of the order `Obj.El (.set b)` stores; `Obj.bridge` ties it to `Obj.El` and `Obj.key`. -/
def Obj.ElK : Obj → KT
  | .atom t => ⟨Carrier t, atomKeyAt t⟩
  | .prod a b => ⟨a.ElK.1 × b.ElK.1, fun p => a.ElK.2 p.1 ++ b.ElK.2 p.2⟩
  | .arr b => ⟨List b.ElK.1, fun xs => xs.foldr (fun x k => 1 :: b.ElK.2 x ++ k) [0]⟩
  | .sum a b => ⟨Sum a.ElK.1 b.ElK.1, Sum.elim (fun x => 0 :: a.ElK.2 x) (fun y => 1 :: b.ElK.2 y)⟩
  | .one => ⟨Unit, fun _ => []⟩
  | .fix F => ⟨{l : List F.ShK.1 // TreeOK F.ShK.2.1 l}, fun l => l.1.foldr (fun s k => 1 :: F.ShK.2.2 s ++ k) [0]⟩
  | .set b => ⟨{l : List b.ElK.1 // l.Pairwise (ordVia b.ElK b.ElK.1)},
      fun s => s.1.foldr (fun x k => 1 :: b.ElK.2 x ++ k) [0]⟩
  | .nonEmpty b => ⟨{l : List b.ElK.1 // l ≠ []}, fun l => l.1.foldr (fun x k => 1 :: b.ElK.2 x ++ k) [0]⟩

/-- The scaffold of `Lang.PF.Sh` with the shape key (`Lang.PF.shKey`). -/
def Lang.PF.ShK : {b : Bool} → Lang.PF Obj b → (S : Type) × (S → Nat) × (S → List Nat)
  | _, .one => ⟨Unit, fun _ => 0, fun _ => []⟩
  | _, .const A => ⟨A.ElK.1, fun _ => 0, A.ElK.2⟩
  | _, .X _ => ⟨Unit, fun _ => 1, fun _ => []⟩
  | _, .sum f g _ => ⟨Sum f.ShK.1 g.ShK.1, Sum.elim f.ShK.2.1 g.ShK.2.1,
      Sum.elim (fun x => 0 :: f.ShK.2.2 x) (fun y => 1 :: g.ShK.2.2 y)⟩
  | _, .prod f g _ => ⟨f.ShK.1 × g.ShK.1, fun p => f.ShK.2.1 p.1 + g.ShK.2.1 p.2,
      fun p => f.ShK.2.2 p.1 ++ g.ShK.2.2 p.2⟩
end

mutual
/-- An element of a side: a tuple of its atoms' elements; of `fix F`, the preorder shape rows of one tree
    (`TreeOK`), the `d` column of the stored layout being determined by them; of `set b`, the strictly ascending
    list of its members (`Obj.set_pw`: the order is `Obj.lt`), one list per finite set. -/
@[reducible] def Obj.El : Obj → Type
  | .atom t => Carrier t
  | .prod a b => a.El × b.El
  | .arr b => List b.El
  | .sum a b => Sum a.El b.El
  | .one => Unit
  | .fix F => {l : List F.Sh.1 // TreeOK F.Sh.2 l}
  | .set b => {l : List b.El // l.Pairwise (ordVia b.ElK b.El)}
  | .nonEmpty b => {l : List b.El // l ≠ []}

/-- The shape row type `El(F(1))` of `F` with its count of `X` places: one function, since the count's type names
    the row type. -/
@[reducible] def Lang.PF.Sh : {b : Bool} → Lang.PF Obj b → (S : Type) × (S → Nat)
  | _, .one => ⟨Unit, fun _ => 0⟩
  | _, .const A => ⟨A.El, fun _ => 0⟩
  | _, .X _ => ⟨Unit, fun _ => 1⟩
  | _, .sum f g _ => ⟨Sum f.Sh.1 g.Sh.1, Sum.elim f.Sh.2 g.Sh.2⟩
  | _, .prod f g _ => ⟨f.Sh.1 × g.Sh.1, fun p => f.Sh.2 p.1 + g.Sh.2 p.2⟩
end

mutual
/-- The key of an element, a list of naturals compared lexicographically (`Obj.lt`). At a fixed-width atom it is
    `atomKey` (a symbol at its id, ordered as `i64`). Each key is
    self-delimiting (`Obj.key_prefix`), so a pair's key is its components' keys side by side and orders
    them lexicographically; an array's elements each follow a `1` and the array ends in `0`, so a proper
    prefix sorts first; a sum's tag leads, `inl` before `inr`. A `fix F` element is keyed as the array of its
    preorder shape rows (`Lang.PF.shKey`), the order of its `cells` key; a set as the array of its members. A general
    atom has no kernel order (`orderKind .general = none`) and keys as `[]`: all general atoms tie. -/
def Obj.key : (A : Obj) → A.El → List Nat
  | .atom .u1, x => atomKey (.u1 (x : Bool))
  | .atom .u8, x => atomKey (.u8 (x : UInt8))
  | .atom .char, x => atomKey (.char (x : UInt8))
  | .atom .i8, x => atomKey (.i8 (x : Int8))
  | .atom .i16, x => atomKey (.i16 (x : Int16))
  | .atom .i32, x => atomKey (.i32 (x : Int32))
  | .atom .date, x => atomKey (.date (x : Int32))
  | .atom .i64, x => atomKey (.i64 (x : Int64))
  | .atom .datetime, x => atomKey (.datetime (x : Int64))
  | .atom .f32, x => atomKey (.f32 (x : UInt32))
  | .atom .f64, x => atomKey (.f64 (x : UInt64))
  | .atom .sym, x => atomKey (.sym (x : UInt64))
  | .atom .general, _ => []
  | .prod a b, (x, y) => a.key x ++ b.key y
  | .arr b, xs => (xs : List b.El).foldr (fun x k => 1 :: b.key x ++ k) [0]
  | .sum a _, .inl x => 0 :: a.key x
  | .sum _ b, .inr y => 1 :: b.key y
  | .one, () => []
  | .fix F, l => (l.1 : List F.Sh.1).foldr (fun s k => 1 :: F.shKey s ++ k) [0]
  | .set b, s => (s.1 : List b.El).foldr (fun x k => 1 :: b.key x ++ k) [0]
  | .nonEmpty b, l => (l.1 : List b.El).foldr (fun x k => 1 :: b.key x ++ k) [0]
/-- The key of a shape row of `F`, as `Obj.key` of `F(1)`: a constant by its object's key, a sum's tag first (a band's
null `inl` first), a product its components' keys side by side, `1` and `X` nothing. -/
def Lang.PF.shKey : {b : Bool} → (F : Lang.PF Obj b) → F.Sh.1 → List Nat
  | _, .one, _ => []
  | _, .const A, x => A.key x
  | _, .X _, _ => []
  | _, .sum f g _, x => match (x : Sum f.Sh.1 g.Sh.1) with
    | .inl x => 0 :: f.shKey x
    | .inr y => 1 :: g.shKey y
  | _, .prod f g _, x => f.shKey (x : f.Sh.1 × g.Sh.1).1 ++ g.shKey (x : f.Sh.1 × g.Sh.1).2
end

/-- q's `asc` order on `A`: `x` before `y`, the lexicographic order of their keys (`Obj.key`). -/
def Obj.lt (A : Obj) (x y : A.El) : Prop := A.key x < A.key y

instance (A : Obj) (x y : A.El) : Decidable (A.lt x y) := inferInstanceAs (Decidable (A.key x < A.key y))

/-- The `.set` case of `Obj.bridge`, over any keyed carrier `p` that is `⟨T, k⟩` (a `rw` cannot abstract `b.ElK` under
    `(set b).key`). -/
theorem setK (p : KT) (T : Type) (k : T → List Nat) (e : p = ⟨T, k⟩) :
    (⟨{l : List p.1 // l.Pairwise (ordVia p p.1)}, fun s => s.1.foldr (fun x acc => 1 :: p.2 x ++ acc) [0]⟩ : KT)
      = ⟨{l : List T // l.Pairwise (ordVia p T)}, fun s => s.1.foldr (fun x acc => 1 :: k x ++ acc) [0]⟩ := by
  subst e; rfl

mutual
/-- **The scaffold is `El` with `key`**: the one theorem that ties `Obj.ElK`'s repeated clauses to `Obj.El`,
    `Obj.key`. -/
theorem Obj.bridge : (A : Obj) → A.ElK = ⟨A.El, A.key⟩
  | .atom t => congrArg (Sigma.mk _) (funext fun x => by cases t <;> rfl)
  | .prod a b => by
    rw [Obj.ElK, Obj.bridge a, Obj.bridge b]; exact congrArg (Sigma.mk _) (funext fun ⟨_, _⟩ => rfl)
  | .arr b => by rw [Obj.ElK, Obj.bridge b]; rfl
  | .sum a b => by
    rw [Obj.ElK, Obj.bridge a, Obj.bridge b]; exact congrArg (Sigma.mk _) (funext fun x => by cases x <;> rfl)
  | .one => congrArg (Sigma.mk _) (funext fun ⟨⟩ => rfl)
  | .fix F => by rw [Obj.ElK, Lang.PF.shBridge F]; rfl
  | .set b => setK b.ElK b.El b.key (Obj.bridge b)
  | .nonEmpty b => by rw [Obj.ElK, Obj.bridge b]; rfl
/-- `Obj.bridge` for shape rows. -/
theorem Lang.PF.shBridge : {c : Bool} → (F : Lang.PF Obj c) → F.ShK = ⟨F.Sh.1, F.Sh.2, F.shKey⟩
  | _, .one => rfl
  | _, .const A => by rw [Lang.PF.ShK, Obj.bridge A]; rfl
  | _, .X _ => rfl
  | _, .sum f g _ => by
    rw [Lang.PF.ShK, Lang.PF.shBridge f, Lang.PF.shBridge g]
    exact congrArg (Sigma.mk _) (congrArg (Prod.mk _) (funext fun x => by cases x <;> rfl))
  | _, .prod f g _ => by rw [Lang.PF.ShK, Lang.PF.shBridge f, Lang.PF.shBridge g]; rfl
end

/-- The set carrier's order is `Obj.lt`. -/
theorem Obj.ordVia_iff (b : Obj) (x y : b.El) : ordVia b.ElK b.El x y ↔ b.lt x y := by
  rw [Obj.bridge b]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

theorem Obj.set_pw (b : Obj) (l : List b.El) : l.Pairwise (ordVia b.ElK b.El) ↔ l.Pairwise b.lt :=
  ⟨fun h => h.imp fun h => (b.ordVia_iff _ _).1 h, fun h => h.imp fun h => (b.ordVia_iff _ _).2 h⟩

/-- The set whose ascending list is `l`: with `Obj.set_sorted` and `Obj.setRd`, the only places the scaffold's order is
    seen. -/
def Obj.setOf (b : Obj) (l : List b.El) (h : l.Pairwise b.lt) : (Obj.set b).El := ⟨l, (b.set_pw l).2 h⟩

theorem Obj.set_sorted {b : Obj} (s : (Obj.set b).El) : s.1.Pairwise b.lt := (b.set_pw s.1).1 s.2

/-- The set whose members are the rows `l`, the empty set where they do not ascend: the one reading of a `set b` cell,
    as `Obj.treeOf` reads a `fix F` cell. -/
def Obj.setRd (b : Obj) (l : List b.El) : (Obj.set b).El :=
  if h : l.Pairwise b.lt then b.setOf l h else b.setOf [] .nil

mutual
/-- The element a row reads where its side holds no value at all (a side of `0` values), the one position no
    clamp can land in: what a gather past the side reads — an atom's `default` (q's null), an empty array, a
    sum's `inl` of its left side's own. -/
def Obj.dflt : (A : Obj) → A.El
  | .atom _ => default
  | .prod a b => (a.dflt, b.dflt)
  | .arr _ => []
  | .sum a _ => .inl a.dflt
  | .one => ()
  | .fix F => ⟨[(F.base rfl).1], by simp [TreeOK, treeNeed, (F.base rfl).2]⟩
  | .set b => b.setOf [] .nil
  | .nonEmpty b => ⟨[b.dflt], by simp⟩

/-- A row of `F` with no `X` place (`F` has one: its index), the leaf of the default tree `Obj.dflt (fix F)`. -/
def Lang.PF.base : {c : Bool} → (F : Lang.PF Obj c) → c = true → {s : F.Sh.1 // F.Sh.2 s = 0}
  | _, .one, _ => ⟨(), rfl⟩
  | _, .const A, _ => ⟨A.dflt, rfl⟩
  | _, .X _, h => nomatch h
  | _, .sum (a := true) f _ _, _ => ⟨.inl (f.base rfl).1, (f.base rfl).2⟩
  | _, .sum (a := false) _ g e, h => ⟨.inr (g.base (by simp_all)).1, (g.base (by simp_all)).2⟩
  | _, .prod (a := a) (b := b) f g e, h =>
    have ha : a = true := by cases a <;> simp_all
    have hb : b = true := by cases b <;> simp_all
    ⟨((f.base ha).1, (g.base hb).1), by simp [(f.base ha).2, (g.base hb).2]⟩

/-- A shape row of any `F`, where a row is read from a column that holds none (`PF.Cols` rows past a side). -/
def Lang.PF.shDflt : {b : Bool} → (F : Lang.PF Obj b) → F.Sh.1
  | _, .one => ()
  | _, .const A => A.dflt
  | _, .X _ => ()
  | _, .sum f _ _ => .inl f.shDflt
  | _, .prod f g _ => (f.shDflt, g.shDflt)
end

/-- The tree whose preorder rows are `l`, `Obj.dflt` where they are no tree: the one reading of a `fix F` cell. -/
def Obj.treeOf (F : Lang.PF Obj true) (l : List F.Sh.1) : (Obj.fix F).El :=
  if h : TreeOK F.Sh.2 l then ⟨l, h⟩ else Obj.dflt _

/-- Read a non-empty list cell, using its singleton default for an empty slice. -/
def Obj.nonEmptyRd (b : Obj) (l : List b.El) : (Obj.nonEmpty b).El :=
  if h : l ≠ [] then ⟨l, h⟩ else Obj.dflt _

/-- The objects `PF` is read over: the unit and the two constructors `F(A)` is built with. -/
class Lang.PF.Ob (O : Type) where
  one : O
  prod : O → O → O
  sum : O → O → O

instance : Lang.PF.Ob Obj := ⟨.one, .prod, .sum⟩

/-- `F(σ)`: the position `X i` replaced by `σ i`, every other node its same-named object constructor. A `PF` under
    `Obj.fix` has every position the recursion place, read at one object (`fun _ => A`). -/
def Lang.PF.app {O : Type} [o : Lang.PF.Ob O] : {b : Bool} → Lang.PF O b → (Nat → O) → O
  | _, .one, _ => o.one
  | _, .const C, _ => C
  | _, .X i, σ => σ i
  | _, .sum F G _, σ => o.sum (F.app σ) (G.app σ)
  | _, .prod F G _, σ => o.prod (F.app σ) (G.app σ)

/-- The atom a sum side `a + b` stores in band, if any: `1+t` with `t` a type whose column has blocks
    (`QAtomicType.width`) is ONE nullable column `Opt t` (design card "atom+1", decision K), the null `inl ()` first in
    the standard sum order as in q; every other sum, `1+general` included (its payload has no block to flag), a tag and
    a position per row into two payloads. -/
def Obj.band : Obj → Obj → Option QAtomicType
  | .one, .atom t => t.width.map fun _ => t
  | _, _ => none

theorem Obj.band_some {a b : Obj} {t : QAtomicType} (h : Obj.band a b = some t) : a = .one ∧ b = .atom t := by
  unfold Obj.band at h; split at h
  · rename_i t'; cases hw : t'.width <;> simp [hw] at h; subst h; exact ⟨rfl, rfl⟩
  · cases h

/-- The row of a band column read as `a + b`: the null `inl ()`, a value `inr`. -/
def Obj.optEl {a b : Obj} {t : QAtomicType} (h : Obj.band a b = some t) (v : Option (El t)) : (Obj.sum a b).El := by
  obtain ⟨rfl, rfl⟩ := Obj.band_some h; exact v.elim (.inl ()) .inr

/-- A row of `a + b` as the band column's element: `Obj.optEl`'s inverse. -/
def Obj.optOf {a b : Obj} {t : QAtomicType} (h : Obj.band a b = some t) (v : (Obj.sum a b).El) : Option (El t) := by
  obtain ⟨rfl, rfl⟩ := Obj.band_some h; exact v.elim (fun _ => none) some

/-- How a sum side of `n` rows is stored, by `Obj.band`: the band's one `Opt` column, or a tag and the two summand
    sides, each `n` rows (`va`, `vb` their columns at a count): dense, a row holds its value in its own side's column and
    `0` (`Vals.zeros`) in the other's. -/
@[reducible] def SumCols (va vb : USize → Type) (n : USize) : Option QAtomicType → Type
  | some t => Opt t n
  | none => Arr .u1 n × va n × vb n

/-- A sum side's columns, split by the band atom `o` (`Obj.band`): the band's one `Opt` column, or a tag and the two
    summand columns (`va`, `vb` at the row count). -/
inductive SV (va vb : USize → Type) (n : USize) (o : Option QAtomicType) where
  | opt {t : QAtomicType} (h : o = some t) (x : Opt t n)
  | gen (h : o = none) (tag : Arr .u1 n) (x : va n) (y : vb n)

/-- `SumCols` taken apart by its band atom: the one entry to a sum side's columns, for `Obj` and `PF` alike. -/
def scView {va vb : USize → Type} {n : USize} : (o : Option QAtomicType) → SumCols va vb n o → SV va vb n o
  | some _, x => .opt rfl x
  | none, ⟨tag, x, y⟩ => .gen rfl tag x y

/-- `scView` put back: the columns of a sum side from the view a writer builds. -/
def SV.cols {va vb : USize → Type} {n : USize} {bd : Option QAtomicType} : SV va vb n bd → SumCols va vb n bd
  | .opt h x => h ▸ (x : SumCols va vb n (some _))
  | .gen h tag x y => h ▸ (⟨tag, x, y⟩ : SumCols va vb n none)

/-- An atom column at ownership `o`: `Arr` where every row is owned (`false`), `Opt` where a row the column does not own
    is the in-band null (`true`, a summand of a dense sum). -/
@[reducible] def ColB : Bool → QAtomicType → USize → Type
  | false, t, n => Arr t n
  | true, t, n => Opt t n

mutual
/-- `n` values of `A`, one column per atom, side by side (struct of arrays): nothing boxed. `o` says whether a row may be
    a row the column does not own: `false` at the top, `true` inside a sum summand, whose leaves are `Opt` and hold the
    in-band null in the rows of the other summand. An `arr b` column is one flat payload of `m` values of `b` (always
    `false`: a payload row is owned) and two long columns `lo`, `hi`: row `i` is the slice `[lo i, hi i)` of the payload,
    so picking rows gathers `lo` and `hi` and copies no flat value. A `sum a b` column is a tag and two summand columns of
    `n` rows (`ValsB true`), `a`'s (tag `false`) and `b`'s (tag `true`), the other summand's rows null: picking rows
    gathers all three. `o` is a parameter, not matched, so a sum, a product and `1` reduce at a variable `o`. -/
@[reducible] def ValsB (o : Bool) : Obj → USize → Type
  | .atom t, n => ColB o t n
  | .prod a b, n => ValsB o a n × ValsB o b n
  | .arr b, n => (m : USize) × ColB o .i64 n × ColB o .i64 n × ValsB false b m
  | .sum a b, n => SumCols (fun l => ValsB true a l) (fun r => ValsB true b r) n (Obj.band a b)
  | .one, _ => Unit
  -- the fields of `arr` (architecture §8.7): the cell `i` is the slice `[lo i, hi i)` of the `m` preorder shape rows,
  -- the payload being their `d` column (the child counts) and the columns of `F`'s shapes
  | .fix F, n => (m : USize) × ColB o .i64 n × ColB o .i64 n × Arr .i64 m × Lang.PF.Cols false F m
  -- the columns of `arr b`: a set is stored as its ascending array
  | .set b, n => (m : USize) × ColB o .i64 n × ColB o .i64 n × ValsB false b m
  | .nonEmpty b, n => (m : USize) × ColB o .i64 n × ColB o .i64 n × ValsB false b m

/-- The columns of `m` shape rows of `F` (`Lang.PF.Sh`): `X` and `1` hold nothing, a constant its object's side, a sum
    its band or its tag and two summands, a product both. `b` is the index of `F`, so a sum reads `F.app .one`'s band. -/
@[reducible] def Lang.PF.Cols (o : Bool) : {b : Bool} → Lang.PF Obj b → USize → Type
  | _, .one, _ => Unit
  | _, .const A, n => ValsB o A n
  | _, .X _, _ => Unit
  | _, .sum f g _, n => SumCols (fun l => Lang.PF.Cols true f l) (fun r => Lang.PF.Cols true g r) n
      (Obj.band (f.app fun _ => .one) (g.app fun _ => .one))
  | _, .prod f g _, n => Lang.PF.Cols o f n × Lang.PF.Cols o g n
end

/-- Every row owned: the sides of a table. -/
@[reducible] def Vals : Obj → USize → Type := ValsB false

/-- A sum side's columns, split by `Obj.band`: `SV` at the band of `a + b`. -/
abbrev SumV (a b : Obj) (n : USize) : Type := SV (fun l => ValsB true a l) (fun r => ValsB true b r) n (Obj.band a b)

/-- `ValsB o (.sum a b)` taken apart by `Obj.band`: the one entry to a sum side's columns. -/
def ValsB.view {o : Bool} {a b : Obj} {n : USize} (x : ValsB o (.sum a b) n) : SumV a b n :=
  go (Obj.band a b) rfl x
where
  go : (o : Option QAtomicType) → Obj.band a b = o →
      SumCols (fun l => ValsB true a l) (fun r => ValsB true b r) n o → SumV a b n
    | some _, hb, x => .opt hb x
    | none, hb, ⟨tag, x, y⟩ => .gen hb tag x y

/-- The sum side of the band column `x` (`Obj.band a b = some t`). -/
def ValsB.ofOpt {o : Bool} {a b : Obj} {n : USize} {t : QAtomicType} (h : Obj.band a b = some t) (x : Opt t n) :
    ValsB o (.sum a b) n :=
  show SumCols (fun l => ValsB true a l) (fun r => ValsB true b r) n (Obj.band a b) from
    h ▸ (x : SumCols (fun l => ValsB true a l) (fun r => ValsB true b r) n (some t))

/-- The sum side of a tag and two summand columns (`Obj.band a b = none`). -/
def ValsB.ofGen {o : Bool} {a b : Obj} {n : USize} (h : Obj.band a b = none) (tag : Arr .u1 n) (x : ValsB true a n)
    (y : ValsB true b n) : ValsB o (.sum a b) n :=
  show SumCols (fun l => ValsB true a l) (fun r => ValsB true b r) n (Obj.band a b) from
    h ▸ (⟨tag, x, y⟩ : SumCols (fun l => ValsB true a l) (fun r => ValsB true b r) n none)

/-- Row `i` of an atom column at ownership `o`; a null row of an `Opt` reads `t`'s `default`, the value no owned row has
    to read (`Vals.WFOn`). -/
def ColB.get : {o : Bool} → {t : QAtomicType} → {n : USize} → ColB o t n → Fin n.toNat → El t
  | false, _, _, x, i => Arr.get x i
  | true, _, _, x, i => (Opt.get x i).getD default

/-- An atom side's payload and rows by field notation: `x.enc`, `x.get i` on `x : Vals (.atom t) n` resolve to the `Arr`'s,
    as before `ValsB` (whose `ColB.enc`/`ColB.get` take an ownership a unifier cannot guess from `Vals`). -/
abbrev Vals.enc {t : QAtomicType} {n : USize} (x : Vals (.atom t) n) : Enc := Arr.enc (t := t) x

/-- See `Vals.enc`. -/
abbrev Vals.get {t : QAtomicType} {n : USize} (x : Vals (.atom t) n) (i : Fin n.toNat) : El t := Arr.get (t := t) x i

/-- The position `k` clamped into `[0, m)`: the nearest position of a side of `m > 0` values. -/
def clampFin (k : Int64) (m : Nat) (h : 0 < m) : Fin m :=
  ⟨min (max k.toInt 0).toNat (m - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩

/-- The slice `[lo i, hi i)` of a payload of `m` rows read by `r`, clamped into `[0, m)`: the one reading of an `arr`
    cell, and of a `fix F` cell. -/
def sliceRows {α : Type} {o : Bool} {n m : USize} (lo hi : ColB o .i64 n) (i : Fin n.toNat) (r : Fin m.toNat → α) :
    List α :=
  (List.finRange m.toNat).filterMap fun j =>
    if (ColB.get lo i).toInt ≤ (j.1 : Int) ∧ (j.1 : Int) < (ColB.get hi i).toInt then some (r j) else none

/-- Row `i` of a sum side read from the view of its columns: the band's `optEl`, or the summand the tag names. `ra`,
    `rb` read a summand's row, so `ValsB.row` and `Lang.PF.row` share this one reading of `SumCols`. -/
def sumRowOf {va vb : USize → Type} {α β : Type} {n : USize} {bd : Option QAtomicType}
    (optEl : {t : QAtomicType} → bd = some t → Option (El t) → Sum α β)
    (ra : va n → Fin n.toNat → α) (rb : vb n → Fin n.toNat → β) (i : Fin n.toNat) : SV va vb n bd → Sum α β
  | .opt h x => optEl h (x.get i)
  | .gen _ tag x y => if tag.get i then .inr (rb y i) else .inl (ra x i)

/-- The band row of a `PF` sum read as `Sum f.Sh.1 g.Sh.1`, as `Obj.optEl` reads `a + b`: the null `inl`, a value `inr`. -/
def Lang.PF.optEl {a b : Bool} (f : Lang.PF Obj a) (g : Lang.PF Obj b) {t : QAtomicType}
    (h : Obj.band (f.app fun _ => .one) (g.app fun _ => .one) = some t) (v : Option (El t)) : Sum f.Sh.1 g.Sh.1 := by
  obtain ⟨hf, hg⟩ := Obj.band_some h
  cases g with
  | const A =>
    simp only [Lang.PF.app] at hg; subst hg
    cases f with
    | one => exact v.elim (.inl ()) .inr
    | X => exact v.elim (.inl ()) .inr
    | const B => simp only [Lang.PF.app] at hf; subst hf; exact v.elim (.inl ()) .inr
    | sum _ _ _ => exact nomatch hf
    | prod _ _ _ => exact nomatch hf
  | one => exact nomatch hg
  | X => exact nomatch hg
  | sum _ _ _ => exact nomatch hg
  | prod _ _ _ => exact nomatch hg

mutual
/-- The value at row `i`, read across the columns. An array row is its slice clamped to `[0, m)`, so every
    `lo`, `hi` reads as an array. A sum row is the value of the side its tag names, at the row itself. A `fix F` row is
    its slice read as preorder rows, `Obj.dflt` where they are no tree (`Obj.treeOf`). -/
def ValsB.row : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → Fin n.toNat → A.El
  | _, .atom _, _, x, i => ColB.get x i
  | _, .prod _ _, _, x, i => (ValsB.row x.1 i, ValsB.row x.2 i)
  | _, .arr _, _, ⟨_, lo, hi, f⟩, i => sliceRows lo hi i (ValsB.row f)
  | _, .sum a b, _, s, i => sumRowOf Obj.optEl (fun x j => ValsB.row (o := true) (A := a) x j)
      (fun y j => ValsB.row (o := true) (A := b) y j) i (ValsB.view s)
  | _, .one, _, _, _ => ()
  | _, .fix F, _, ⟨_, lo, hi, _, f⟩, i => Obj.treeOf F (sliceRows lo hi i (Lang.PF.row f))
  | _, .set b, _, ⟨_, lo, hi, f⟩, i => Obj.setRd b (sliceRows lo hi i (ValsB.row f))
  | _, .nonEmpty b, _, ⟨_, lo, hi, f⟩, i => Obj.nonEmptyRd b (sliceRows lo hi i (ValsB.row f))
/-- The shape row `i` of the columns `x` of `F`, as `ValsB.row` reads a `fix F` payload. -/
def Lang.PF.row : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n → Fin n.toNat → F.Sh.1
  | _, _, .one, _, _, _ => ()
  | _, _, .const _, _, x, i => ValsB.row x i
  | _, _, .X _, _, _, _ => ()
  | _, _, .sum f g _, _, s, i => sumRowOf (Lang.PF.optEl f g) (fun x j => Lang.PF.row (o := true) (F := f) x j)
      (fun y j => Lang.PF.row (o := true) (F := g) y j) i (scView _ s)
  | _, _, .prod _ _ _, _, x, i => (Lang.PF.row x.1 i, Lang.PF.row x.2 i)
end

-- Kept with no caller: an atom side's row is the `Arr`'s element, the `List` reading of a side.
@[simp] theorem Vals.row_atom {t : QAtomicType} {n : USize} (x : Arr t n) (i : Fin n.toNat) :
    ValsB.row (o := false) (A := .atom t) x i = x.get i := rfl

/-- Every row of `x` in position order, `Array.ofFn (ValsB.row x)`, as `Tab.toList` runs it: each column read once
    front to back. `ValsB.row` at an `arr` side scans all `m` payload values per row, reading `lo i` and `hi i` at
    each, which over all rows is `n * m` reads; here a row is the payload's slice `[lo i, hi i)`, the clamp
    `ValsB.row` applies, and a sum row indexes its side's rows by the clamped position. An atom column is read through
    `Arr.get`, the one reader, so a gate that walks compiled code stops at it. -/
def Arr.rowsImpl {t : QAtomicType} {n : USize} (x : Arr t n) : Array (El t) :=
  let s := x.enc.starts; Array.ofFn (x.getWith s)

def ColB.rowsImpl : {o : Bool} → {t : QAtomicType} → {n : USize} → ColB o t n → Array (El t)
  | false, _, _, x => Arr.rowsImpl x
  | true, _, n, x => let s := x.enc.starts; Array.ofFn (n := n.toNat) fun i => (Opt.getWith s x i).getD default

/-- The slices `[lo i, hi i)` of the payload rows `fs`, one per cell, clamped as `Array.extract` does: the one fast
    reading of an `arr` cell and of a `fix F` cell (`sliceRows` its specification). -/
def sliceRowsImpl {α : Type} {o : Bool} {n : USize} (fs : Array α) (lo hi : ColB o .i64 n) : Array (List α) :=
  let los := ColB.rowsImpl lo; let his := ColB.rowsImpl hi
  Array.ofFn (n := n.toNat) fun i => (fs.extract (los[i]?.getD 0).toInt.toNat (his[i]?.getD 0).toInt.toNat).toList

/-- A sum side's rows read once from the view of its columns, as `sumRowOf` reads one: `da`, `db` stand for a row the
    summand has no value at. -/
def sumRowsOf {va vb : USize → Type} {α β : Type} {n : USize} {bd : Option QAtomicType}
    (optEl : {t : QAtomicType} → bd = some t → Option (El t) → Sum α β)
    (rx : va n → Array α) (ry : vb n → Array β) (da : α) (db : β) : SV va vb n bd → Array (Sum α β)
  | .opt h x => let s := x.enc.starts; Array.ofFn (n := n.toNat) fun i => optEl h (x.getWith s i)
  | .gen _ tag x y =>
    let xs := rx x; let ys := ry y; let tags := Arr.rowsImpl tag
    Array.ofFn (n := n.toNat) fun i => if tags[i]?.getD false then .inr (ys[i]?.getD db) else .inl (xs[i]?.getD da)

mutual
def ValsB.rowsImpl : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → Array A.El
  | _, .atom _, _, x => ColB.rowsImpl x
  | _, .prod _ _, _, x => (ValsB.rowsImpl x.1).zip (ValsB.rowsImpl x.2)
  | _, .arr _, _, ⟨_, lo, hi, f⟩ => sliceRowsImpl (ValsB.rowsImpl f) lo hi
  | _, .sum a b, _, s => sumRowsOf Obj.optEl (fun x => ValsB.rowsImpl (o := true) (A := a) x)
      (fun y => ValsB.rowsImpl (o := true) (A := b) y) a.dflt b.dflt (ValsB.view s)
  | _, .one, n, _ => Array.replicate n.toNat ()
  | _, .fix F, _, ⟨_, lo, hi, _, f⟩ => (sliceRowsImpl (Lang.PF.rowsImpl f) lo hi).map (Obj.treeOf F)
  | _, .set b, _, ⟨_, lo, hi, f⟩ => (sliceRowsImpl (ValsB.rowsImpl f) lo hi).map b.setRd
  | _, .nonEmpty b, _, ⟨_, lo, hi, f⟩ => (sliceRowsImpl (ValsB.rowsImpl f) lo hi).map b.nonEmptyRd
def Lang.PF.rowsImpl : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n → Array F.Sh.1
  | _, _, .one, n, _ => Array.replicate n.toNat ()
  | _, _, .const _, _, x => ValsB.rowsImpl x
  | _, _, .X _, n, _ => Array.replicate n.toNat ()
  | _, _, .sum f g _, _, s => sumRowsOf (Lang.PF.optEl f g) (fun x => Lang.PF.rowsImpl (o := true) (F := f) x)
      (fun y => Lang.PF.rowsImpl (o := true) (F := g) y) f.shDflt g.shDflt (scView _ s)
  | _, _, .prod _ _ _, _, x => (Lang.PF.rowsImpl x.1).zip (Lang.PF.rowsImpl x.2)
end

private theorem slice_aux {α : Type} (n : Nat) (g : Fin n → α) (a b : Nat) :
    (List.finRange n).filterMap (fun j => if a ≤ j.1 ∧ j.1 < b then some (g j) else none) =
      ((List.ofFn g).take b).drop a := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map, List.ofFn_succ]
    have h := ih (fun i => g i.succ)
    cases a with
    | zero =>
      cases b with
      | zero => simp [Function.comp_def]
      | succ b =>
        have := h 0 b
        simp only [Function.comp_def, Fin.val_succ, Fin.val_zero] at this ⊢
        simp [Nat.succ_lt_succ_iff] at this ⊢
        exact this
    | succ a => cases b <;> simp [Function.comp_def] <;> exact h _ _

theorem Arr.rowsImpl_eq {t : QAtomicType} {n : USize} (x : Arr t n) : Arr.rowsImpl x = Array.ofFn x.get := by
  unfold Arr.rowsImpl; exact congrArg Array.ofFn (funext (Arr.getWith_starts x))

theorem ColB.rowsImpl_eq {o : Bool} {t : QAtomicType} {n : USize} (x : ColB o t n) :
    ColB.rowsImpl x = Array.ofFn (ColB.get x) := by
  cases o
  · exact Arr.rowsImpl_eq x
  · exact congrArg Array.ofFn (funext fun i => by simp only [Opt.getWith_starts]; rfl)

/-- `sliceRowsImpl` of a payload `Array.ofFn r` is `sliceRows`'s clamp at every cell (the `arr` and the `fix F` case). -/
theorem sliceRowsImpl_eq {α : Type} {o : Bool} {n m : USize} (r : Fin m.toNat → α) (lo hi : ColB o .i64 n) :
    sliceRowsImpl (Array.ofFn r) lo hi = Array.ofFn fun i => sliceRows lo hi i r := by
  unfold sliceRowsImpl
  rw [ColB.rowsImpl_eq lo, ColB.rowsImpl_eq hi]
  refine congrArg Array.ofFn (funext fun i => ?_)
  simp only [sliceRows, Array.toList_extract, Array.toList_ofFn, List.extract, ← List.drop_take]
  have e1 : (Array.ofFn (ColB.get lo))[i]?.getD 0 = ColB.get lo i := by simp
  have e2 : (Array.ofFn (ColB.get hi))[i]?.getD 0 = ColB.get hi i := by simp
  rw [e1, e2, ← slice_aux]
  congr 1; funext j
  simp only [Int.toNat_le, Int.lt_toNat]

/-- `sumRowsOf` is `Array.ofFn` of `sumRowOf` when each summand's rows are (`rx`, `ry` read as `ra`, `rb`, and `da`,
    `db` are the rows past a summand: `ra`, `rb` read none of them, the tag only naming rows in range). -/
theorem sumRowsOf_eq {va vb : USize → Type} {α β : Type} {n : USize} {bd : Option QAtomicType}
    (optEl : {t : QAtomicType} → bd = some t → Option (El t) → Sum α β)
    (rx : va n → Array α) (ry : vb n → Array β) (ra : va n → Fin n.toNat → α) (rb : vb n → Fin n.toNat → β)
    (da : α) (db : β) (hx : ∀ x, rx x = Array.ofFn (ra x)) (hy : ∀ y, ry y = Array.ofFn (rb y)) (v : SV va vb n bd) :
    sumRowsOf optEl rx ry da db v = Array.ofFn fun i => sumRowOf optEl ra rb i v := by
  cases v with
  | opt h x => exact congrArg Array.ofFn (funext fun i => by simp only [Opt.getWith_starts]; rfl)
  | gen h tag x y =>
    simp only [sumRowsOf, sumRowOf, hx, hy, Arr.rowsImpl_eq tag]
    refine congrArg Array.ofFn (funext fun i => ?_)
    simp [i.2]

mutual
/-- `ValsB.rowsImpl` is `Array.ofFn ValsB.row`, with no well-formedness: each of `ValsB.row`'s clamps (a slice's `lo`
    below `0`, its `hi` above `m`, `hi ≤ lo`) is what `Array.extract` does at the same bounds. -/
theorem ValsB.rowsImpl_eq : {o : Bool} → {A : Obj} → {n : USize} → (x : ValsB o A n) →
    ValsB.rowsImpl x = Array.ofFn (ValsB.row x)
  | _, .atom _, _, x => ColB.rowsImpl_eq x
  | _, .prod _ _, _, x => by
    rw [ValsB.rowsImpl, ValsB.rowsImpl_eq x.1, ValsB.rowsImpl_eq x.2]
    ext i <;> simp [ValsB.row]
  | _, .arr _, _, ⟨m, lo, hi, f⟩ => by
    rw [ValsB.rowsImpl, ValsB.rowsImpl_eq f, sliceRowsImpl_eq]; rfl
  | _, .sum a b, n, s => by
    unfold ValsB.rowsImpl
    exact sumRowsOf_eq _ _ _ _ _ _ _ (fun x => ValsB.rowsImpl_eq x) (fun y => ValsB.rowsImpl_eq y) _
  | _, .one, _, _ => by ext i <;> simp [ValsB.rowsImpl, ValsB.row]
  | _, .fix F, _, ⟨m, lo, hi, d, f⟩ => by
    rw [ValsB.rowsImpl, Lang.PF.rowsImpl_eq f, sliceRowsImpl_eq]; ext i <;> simp [ValsB.row]
  | _, .set b, _, ⟨m, lo, hi, f⟩ => by
    rw [ValsB.rowsImpl, ValsB.rowsImpl_eq f, sliceRowsImpl_eq]; ext i <;> simp [ValsB.row]
  | _, .nonEmpty b, _, ⟨m, lo, hi, f⟩ => by
    rw [ValsB.rowsImpl, ValsB.rowsImpl_eq f, sliceRowsImpl_eq]; ext i <;> simp [ValsB.row]
/-- `Lang.PF.rowsImpl` is `Array.ofFn Lang.PF.row`: `ValsB.rowsImpl_eq` for a `fix F` payload. -/
theorem Lang.PF.rowsImpl_eq : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (x : Lang.PF.Cols o F n) →
    Lang.PF.rowsImpl x = Array.ofFn (Lang.PF.row x)
  | _, _, .one, _, _ => by ext i <;> simp [Lang.PF.rowsImpl, Lang.PF.row]
  | _, _, .const _, _, x => ValsB.rowsImpl_eq x
  | _, _, .X _, _, _ => by ext i <;> simp [Lang.PF.rowsImpl, Lang.PF.row]
  | _, _, .sum f g _, _, s => by
    unfold Lang.PF.rowsImpl
    exact sumRowsOf_eq _ _ _ _ _ _ _ (fun x => Lang.PF.rowsImpl_eq x) (fun y => Lang.PF.rowsImpl_eq y) _
  | _, _, .prod _ _ _, _, x => by
    rw [Lang.PF.rowsImpl, Lang.PF.rowsImpl_eq x.1, Lang.PF.rowsImpl_eq x.2]
    ext i <;> simp [Lang.PF.row]
end

/-- A relation from `k` to `v`: `n` positions, a key and a value at each — q's dict, two arrays at atoms,
    one column per atom of a product side, so `B×C` stored as two columns IS one side of pairs. -/
structure Tab (k v : Obj) where
  n : USize
  key : Vals k n
  val : Vals v n

namespace Tab

variable {k v : Obj}

/-- The relation `R` denotes: `R x y ↔ ∃ i, key.row i = x ∧ val.row i = y`. -/
def Holds (R : Tab k v) (x : k.El) (y : v.El) : Prop := ∃ i, R.key.row i = x ∧ R.val.row i = y

/-- What `toArray` runs as: `ValsB.rowsImpl` of each side, zipped. -/
def toArrayImpl (R : Tab k v) : Array (k.El × v.El) := (ValsB.rowsImpl R.key).zip (ValsB.rowsImpl R.val)

/-- The pairs in position order as an array, what the run path reads. The body is the specification; the compiler
    replaces it by `toArrayImpl` (`toArray_eq_impl`). -/
def toArray (R : Tab k v) : Array (k.El × v.El) := Array.ofFn fun i => (R.key.row i, R.val.row i)

/-- `toArray` is `toArrayImpl` for every table, well-formed or not (`ValsB.rowsImpl_eq`), so the compiler may swap them. -/
@[csimp] theorem toArray_eq_impl : @toArray = @toArrayImpl := by
  funext k v R
  unfold toArray toArrayImpl
  rw [ValsB.rowsImpl_eq, ValsB.rowsImpl_eq]
  ext i <;> simp

/-- What `toList` runs as: `toArrayImpl`. -/
def toListImpl (R : Tab k v) : List (k.El × v.El) := (toArrayImpl R).toList

/-- The pairs, in position order. The body is the specification; the compiler replaces it by `toListImpl`
    (`toList_eq_impl`). -/
def toList (R : Tab k v) : List (k.El × v.El) := List.ofFn fun i => (R.key.row i, R.val.row i)

@[csimp] theorem toList_eq_impl : @toList = @toListImpl := by
  funext k v R
  unfold toList toListImpl
  rw [← toArray_eq_impl]
  simp [toArray]

-- Kept with no caller: what a `Rel` holds, read off its `List` of pairs.
theorem holds_iff_mem_toList (R : Tab k v) (x : k.El) (y : v.El) : R.Holds x y ↔ (x, y) ∈ R.toList := by
  simp [Holds, toList, List.mem_ofFn]

end Tab

/-! ## Payload helpers on qlean kernels -/

section Payload

open Rel.Kernel

/-- One long as an eight-byte payload: the atom operand of an `av`/`va` kernel call. -/
def one (v : UInt64) : ByteArray := Column.pushBits .empty v 8


end Payload

/-! ## Sanity checks on small literal columns -/

section Checks

open Rel.Column

/-- `Enc.WF` of a literal payload at a literal `USize` count: `decide` cannot reduce `USize.toNat` of a
    numeral, so the count is read as a `Nat` numeral first. -/
macro "wf_lit" : tactic => `(tactic| (unfold Enc.WF; simp only [USize.reduceToNat, QAtomicType.width]; decide))
/-- The size side of `Arr.ofBytes .i64 (packLongs xs)` at a literal count. -/
macro "longs_lit" : tactic => `(tactic| (rw [packLongs_size]; simp [QAtomicType.width]))
/-- A literal count below `2³²` fits a `USize` on every platform (`USize.le_size`). -/
macro "fits_lit" : tactic => `(tactic| (refine Nat.lt_of_lt_of_le ?_ USize.le_size; simp))

private def l3 : Arr .i64 3 := Arr.ofBytes .i64 (packLongs [7, -1, 42]) (by longs_lit)
#guard l3.toList == [7, -1, 42]

private def bs : Arr .u1 3 := Arr.bools 3 (Column.bitAt ⟨#[0b101]⟩)
#guard bs.toList == [true, false, true]

-- `Arr.read` through the kernels is `get`, at a long, a boolean and a column of two blocks
#guard (List.ofFn fun i => (l3.read i).toOption == some (l3.get i)).all id
#guard (List.ofFn fun i => (bs.read i).toOption == some (bs.get i)).all id


-- `Tab.toList` runs as `toListImpl`; the spec `List.ofFn` of the rows is computed beside it. An `arr` side whose
-- slices are in range, past the payload and negative, and a dense `sum` side.
private def ta : Tab .long (.arr .long) := ⟨3, l3, ⟨4, Arr.ofBytes .i64 (packLongs [0, 2, -5]) (by longs_lit),
  Arr.ofBytes .i64 (packLongs [2, 9, 0]) (by longs_lit), Arr.ofBytes .i64 (packLongs [10, 20, 30, 40]) (by longs_lit)⟩⟩
private def tsum : Tab .long (.sum .long .long) :=
  ⟨3, l3, ⟨bs, Opt.ofArr (Arr.ofBytes .i64 (packLongs [0, 6, 0]) (by longs_lit)),
  Opt.ofArr (Arr.ofBytes .i64 (packLongs [9, 0, 9]) (by longs_lit))⟩⟩
#guard (ta.toList : List (Int64 × List Int64)) == [(7, [10, 20]), (-1, [30, 40]), (42, [])]
#guard (ta.toList : List (Int64 × List Int64)) == List.ofFn fun i => (ta.key.row i, ta.val.row i)
#guard (tsum.toList : List (Int64 × Sum Int64 Int64)) == [(7, .inr 9), (-1, .inl 6), (42, .inr 9)]
#guard (tsum.toList : List (Int64 × Sum Int64 Int64)) == List.ofFn fun i => (tsum.key.row i, tsum.val.row i)
-- on a multi-block `foR` side (`Arr.ofFn` encodes), with an `arr` of it
private def big (d : Nat) : Arr .i64 1100 := Arr.ofFn .i64 1100 fun i => (i.1 * 7 % 1000 + d).toUInt64
private def tbig : Tab .long (.arr .long) := ⟨1100, big 0, ⟨1100, big 0, big 3, big 5⟩⟩
#guard (List.ofFn fun i => ((big 3).read i).toOption == some ((big 3).get i)).all id
#guard (tbig.toList : List (Int64 × List Int64)) == List.ofFn fun i => (tbig.key.row i, tbig.val.row i)


end Checks


end Rel

namespace Rel.Alg
open Rel.Kernel

/-- A literal long column, `Coc.encode`d where it is built (`Arr.ofBytes`), its count `xs.length` proved by
    `packLongs_size`; it runs where the count fits a `USize`. -/
@[run_legacy]
def col (xs : List Int64) : Arr .i64 xs.length.toUSize :=
  need (xs.length < USize.size) (fun _ => s!"col: {xs.length} longs do not fit a USize")
    (fun _ => Arr.mk (Enc.blank .i64 _) (Enc.blank_WF .i64 _) (Enc.blank_plain .i64 _)) fun h =>
  Arr.ofBytes .i64 (packLongs xs) (show _ = 8 * _ by rw [packLongs_size, USize.toNat_ofNat_of_lt' h])

/-- The null long. -/
def nul : Int64 := Int64.minValue

end Rel.Alg
