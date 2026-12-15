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
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.Sort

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

/-- Row `i` of the payload `e` of `n` rows through the kernels: the one-row column `kgather` takes from it (null flag
    moved with the word), and that row's 64-bit word, decoded from the one-row answer by `Coc.decode`. -/
def _root_.Rel.Enc.row (n : USize) (e : Enc) (i : Nat) (a : QAtomicType := .i64) : Except String (Enc × UInt64) := do
  let g ← Kernel.kgather 1 (Kernel.Coc.encode (USize.ofNat32 8 (by decide)) (Column.pushBits .empty i.toUInt64 8)) n e a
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

/-- Element `i`, the specification (`read` is the run's). At an atom type it is `Enc.get`'s atom at `i` read back at
    the index; the fallback, the atom of zero bits, is unreachable under `wf`; `general` has the one point `()`. -/
noncomputable def get (x : Arr t n) (i : Fin n.toNat) : El t :=
  match t, x with
  | .general, _ => ()
  | t, x => ((Enc.get t n x.enc i).bind fun a => Carrier.of? t a).getD default

/-- `get` through the kernels (`Enc.row`): an error where `kgather` refuses the layout, else `get` (`Arr.read_sound`). -/
def read (x : Arr t n) (i : Fin n.toNat) : Except String (El t) := (t.ofBits ·.2) <$> x.enc.row n i

/-- `get` at an atom type: `Enc.get`'s atom read back at `t`. -/
theorem get_ne (x : Arr t n) (i : Fin n.toNat) (h : t ≠ .general) :
    x.get i = ((Enc.get t n x.enc i).bind fun a => Carrier.of? t a).getD default := by
  cases t <;> first | exact absurd rfl h | rfl

-- Kept with no caller: the specification of `Arr` as a `List`, `Arr` the implementation, `List` for proofs.

/-- The list as a relation from its positions: `x i y ↔ x[j] = y` at the `j` with `Int64.ofNat j = i`. -/
def Holds (x : Arr t n) (i : Int64) (y : El t) : Prop := ∃ j : Fin n.toNat, Int64.ofNat j = i ∧ x.get j = y


end Arr

/-- The null flags of `e`'s `n` rows as a boolean column, one `kscan .null` on the blocks. -/
def _root_.Rel.Enc.nulMask (n : USize) (e : Enc) : Except String (Arr .u1 n) :=
  match h : Kernel.kscan .null false .i64 .u1 n none [(n, e)] with
  | .ok r => .ok ⟨r.1, (Verify.kscan_closed (fun h => by simp [Kernel.kscanStream] at h) (.inl rfl) h).2⟩
  | .error s => .error s

/-- A nullable column of `n` elements of `t`: the side `1+t` (`Obj.opt (.atom t)`) as ONE column (design card
    "1+atom", decision K), `Arr t n` without its no-null clause. A null row is residual 0 in a flagged block
    (`Column.foRNul`), so a kernel moves and tests it on the encoding. `Enc.NoMin` is beside `Enc.WF`, not in it:
    `Arr` shares `Enc.WF` and may hold `Int64.minValue`. -/
abbrev Opt (t : QAtomicType) (n : USize) := {e : Enc // Enc.WF t n e ∧ Enc.NoMin t n e}

namespace Opt

variable {t : QAtomicType} {n : USize}

/-- The payload, as `Arr.enc`. -/
def enc (x : Opt t n) : Enc := x.1

theorem wf (x : Opt t n) : Enc.WF t n x.enc := x.2.1

/-- No non-null row holds the forbidden word. -/
theorem noMin (x : Opt t n) : Enc.NoMin t n x.enc := x.2.2

/-- `e` under the header `t`, `n`. -/
def mk (e : Enc) (h : Enc.WF t n e) (hM : Enc.NoMin t n e) : Opt t n := ⟨e, h, hM⟩

/-- What a row `Opt.fill` writes reads as: the null, or at `general`, which has no null, its `default`. -/
def filler : (t : QAtomicType) → Option (El t)
  | .general => some ()
  | _ => none

/-- Whether row `i` is the null: tested on the block (`Column.foRNul`: flagged, residual 0), never
    decoded. Only a `foR` payload holds one. -/
noncomputable def isNul (x : Opt t n) (i : Nat) : Bool := match x.enc with
  | .foR md pk => Column.foRNul md pk #[] i
  | _ => false

/-- Row `i` as `t+1`: `none` at the null, else `Arr.get`'s element (`foROpt` read back at `t`). -/
noncomputable def get (x : Opt t n) (i : Fin n.toNat) : Option (El t) :=
  if x.isNul i then none else some (match t, x with
    | .general, _ => ()
    | t, x => ((Enc.get t n x.enc i).bind fun a => Carrier.of? t a).getD default)

/-- `get`'s body: the null test, else the element read back at `t`. -/
theorem get_eq (x : Opt t n) (i : Fin n.toNat) : x.get i = if x.isNul i then none else some (match t, x with
    | .general, _ => ()
    | t, x => ((Enc.get t n x.enc i).bind fun a => Carrier.of? t a).getD default) := rfl

/-- `get` through the kernels: the gathered row's null flag is its one-row `kscan .null` (`Opt.read_sound`). -/
def read (x : Opt t n) (i : Fin n.toNat) : Except String (Option (El t)) := do
  let (g, w) ← x.enc.row n i t
  let r ← Kernel.kscan .null false .i64 .u1 1 none [(1, g)]
  pure (if r.2 == some 1 then none else some (t.ofBits w))

/-- `isNul` of every row as a boolean column, one `kscan .null` on the blocks (`Opt.nulMask_get`). -/
def nulMask (x : Opt t n) : Except String (Arr .u1 n) := x.enc.nulMask n

end Opt


/-- `xs` as a dense long payload, eight bytes each: the literal columns of every module's checks. -/
def packLongs (xs : List Int64) : ByteArray := xs.foldl (fun b x => Column.pushBits b x.toUInt64 8) .empty

theorem packLongs_size (xs : List Int64) : (packLongs xs).size = 8 * xs.length := by
  suffices ∀ b : ByteArray, (xs.foldl (fun b x => Column.pushBits b x.toUInt64 8) b).size = b.size + 8 * xs.length by
    simpa [packLongs] using this .empty
  induction xs with
  | nil => simp
  | cons x xs ih => intro b; rw [List.foldl_cons, ih, Column.pushBits_size, List.length_cons]; omega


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

/-- `Enc.row` answers row `i`: the one-row column carries row `i`'s null flag, and off a null its word is row `i`'s. -/
theorem Enc.row_ok {a t : QAtomicType} {n : USize} {e g : Enc} {i : Nat} {w : UInt64} (hw : Enc.WF t n e)
    (hi : i < n.toNat) (h : e.row n i a = .ok (g, w)) :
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
  have hs : ws.size = 1 := by rw [← hws]; simp
  -- one row: where it is no null the column has none, so even `Int64.minValue` reads back
  have h1m : Column.bitAt nul 0 = false → ∀ j < ws.size, Column.bitAt nul j = false := fun hb j hj => by
    obtain rfl : j = 0 := by omega
    exact hb
  have hf : (foRNuls 1 o)[0]? = (foRNuls n e)[i]? := by
    rw [ho', foRNuls_wordsFoR a ws nul (by simp [hs]) 0 (by omega) fun hb => .inr (h1m hb)]
    cases hN : hasNul e
    · rw [foRNuls_plain hw hN hi]; simp [← hnul, hN, bitAt_empty]
    · rw [foRNuls_bit n e hi]; simp only [← hnul, hN, if_true]
      unfold nulMap
      rw [bitAt_packOf _ _ 0 (by simp)]
      simp
  refine ⟨hf, fun h0 => ?_⟩
  have hbit : Column.bitAt nul 0 = false := by
    have h1 := foRNuls_wordsFoR a ws nul (n := 1) (by simp [hs]) 0 (by omega) fun hb => .inr (h1m hb)
    rw [← ho', hf, h0] at h1
    cases hb' : Column.bitAt nul 0 <;> simp_all
  have hr := raw_wordsFoR_of_bit a ws nul (m := 1) (by simp [hs]) 0 (by omega) hbit (.inr (h1m hbit))
  obtain ⟨md, pk, hE⟩ : ∃ md pk, wordsFoR ws nul 1 a.unsigned a.forbidden = .foR md pk := ⟨_, _, rfl⟩
  rw [← ho'] at hr hE
  subst hE
  have hd := bitsAt_decode (e := .foR md pk) (m := 1) (k := 0) (by simp)
  rw [Nat.mul_zero, hr] at hd
  rw [hd]; subst hws
  have : i < (Enc.raw .i64 n e).size := by rw [hes]; exact hi
  simp [Array.getElem?_eq_getElem this]

/-- `Opt.nulMask` never refuses (`kscan_null_ok`). -/
theorem Opt.nulMask_ne_error {t : QAtomicType} {n : USize} (x : Opt t n) (s : String) : x.nulMask ≠ .error s := by
  obtain ⟨r, hr⟩ := kscan_null_ok n x.enc
  unfold Opt.nulMask Enc.nulMask; split
  · simp
  · rename_i h; rw [hr] at h; cases h

/-- Whether the boolean column `b` is all `0`, one kernel: its forward fill from its own `1`s (the column as its own
segment marks) ends at `0` (`kscan_fill_zero`); `true` carries the fact. The one all-zero test (`Arr.noneK`,
`Enc.toArr`). -/
def Arr.zeroK {n : USize} (b : Arr .u1 n) :
    Except String {z : Bool // z = true → ∀ i : Nat, (b.enc.raw .u1 n)[i]?.getD 0 = 0} :=
  match h : kscan .first false .u1 .u1 n (some b.enc) [(n, b.enc)] with
  | .error s => .error s
  | .ok r => if h0 : r.2 = none ∨ r.2 = some 0 then .ok ⟨true, fun _ => kscan_fill_zero h h0⟩
    else .ok ⟨false, fun e => absurd e (by decide)⟩

/-- **No null where the null mask is all `0`**: `nulMask`'s rows are the flags `foRNuls` (`kscan_null_raw`), and a
column with no row flagged has no flagged block (`hasNul_flags`). -/
theorem Enc.hasNul_of_fill {t : QAtomicType} {n : USize} {e : Enc} {m : Arr .u1 n} (hw : Enc.WF t n e)
    (hm : e.nulMask n = .ok m) (hz : ∀ i : Nat, (m.1.raw .u1 n)[i]?.getD 0 = 0) : hasNul e = false := by
  unfold Enc.nulMask at hm
  split at hm
  · rename_i r' hk
    cases hm
    rw [kscan_null_raw hk] at hz
    rw [hasNul_flags hw, Bool.eq_false_iff]
    simp only [ne_eq, Array.any_eq_true, bne_iff_ne, not_exists]
    intro i hi
    have := hz i
    rw [Array.getElem?_eq_getElem hi, Option.getD_some] at this
    exact fun h => h this
  · cases hm

/-- `e` as a column with no null, on the same encoding: its `nulMask` all `0` (`Arr.zeroK`). On the encoding, not on
`Opt`, because the column it types may hold `Int64.minValue`. -/
def _root_.Rel.Enc.toArr {t : QAtomicType} {n : USize} (e : Enc) (h : Enc.WF t n e) (what : String) :
    Except String (Arr t n) :=
  match hm : e.nulMask n with
  | .error s => .error s
  | .ok m =>
    match Arr.zeroK m with
    | .error s => .error s
    | .ok ⟨true, hz⟩ => .ok ⟨e, h, Enc.hasNul_of_fill h hm (hz rfl)⟩
    | .ok ⟨false, _⟩ => .error s!"{what}: a column holding a null, and its type has none"

/-- `x` as a column with no null (`inl°`, `Enc.toArr`). -/
def Opt.toArr {t : QAtomicType} {n : USize} (x : Opt t n) (what : String) : Except String (Arr t n) :=
  x.enc.toArr x.wf what

/-- `toArr` keeps the encoding. -/
theorem Opt.toArr_enc {t : QAtomicType} {n : USize} {x : Opt t n} {w : String} {y : Arr t n}
    (h : x.toArr w = .ok y) : y.enc = x.enc := by
  unfold Opt.toArr Enc.toArr at h
  split at h
  · cases h
  · rename_i m _
    rcases hz : Arr.zeroK m with _ | ⟨_ | _, _⟩ <;> simp only [hz] at h <;> cases h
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
  unfold Opt.isNul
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
  cases hr : x.enc.row n i t with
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
  unfold Opt.nulMask Enc.nulMask at h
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

/-- The boolean column of the `n` booleans `p`: their 0/1 bytes through the extern encoder at width 1, so a mixed block is the bitmap at width 1 (`get_bools` reads it back). -/
def Arr.bools (n : USize) (p : Nat → Bool) : Arr .u1 n :=
  Arr.mk (Kernel.Coc.encode (USize.ofNat32 1 (by decide)) (Column.packIds 8 n.toNat fun i => (p i).toNat)) (wf_bools p)
    (bools_plain n p)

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
  /-- B&dM's `N`: an `n`-tuple of `b`, a list of length `n` stored in the columns of `arr b`. -/
  | vec (n : Nat) (b : Obj)
  /-- B&dM's `Bag`: a finite multiset of `b` (Mathlib's `Multiset`, a list up to order), stored as the list of one
      of its orders in the columns of `arr b`. -/
  | bag (b : Obj)

instance : Coe QAtomicType Obj := ⟨.atom⟩

/-- The atom the verbs name, so `.long` reads the same at `Obj` as at `QAtomicType`. -/
@[match_pattern, reducible] def Obj.long : Obj := .atom .i64
/-- `ℕ` (architecture row 6′): Lean's `Nat`, stored as a u64 word; the initial algebra of `1 + X`. -/
@[match_pattern, reducible] def Obj.nat : Obj := .atom .nat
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
  | .nat, x => [x]
  | .general, _ => []

/-- A linear order on `α` whose `≤ < min max` and decidability are `α`'s own, read through an injection `f` into a
    linear order that reflects `≤` and `<`: `LinearOrder.lift'` would build a second `≤` beside core's. -/
abbrev LinearOrder.liftOwn {α β : Type} [LinearOrder β] [LE α] [LT α] [Min α] [Max α] [DecidableEq α]
    [DecidableLE α] [DecidableLT α] (f : α → β) (inj : Function.Injective f) (hle : ∀ x y : α, x ≤ y ↔ f x ≤ f y)
    (hlt : ∀ x y : α, x < y ↔ f x < f y) (hmin : ∀ x y : α, min x y = if x ≤ y then x else y)
    (hmax : ∀ x y : α, max x y = if x ≤ y then y else x) : LinearOrder α where
  le_refl x := (hle x x).2 le_rfl
  le_trans x y z h₁ h₂ := (hle x z).2 (((hle x y).1 h₁).trans ((hle y z).1 h₂))
  lt_iff_le_not_ge x y := by rw [hlt, hle, hle]; exact lt_iff_le_not_ge
  le_antisymm x y h₁ h₂ := inj (le_antisymm ((hle x y).1 h₁) ((hle y x).1 h₂))
  le_total x y := by rw [hle, hle]; exact le_total _ _
  toDecidableLE := inferInstance
  toDecidableEq := inferInstance
  toDecidableLT := inferInstance
  min_def := hmin
  max_def := hmax

-- the integer carriers: core's own order (Mathlib has none here), which is their key order (`Obj.lt_atom`)
instance : LinearOrder Int8 := .liftOwn Int8.toInt (fun _ _ => Int8.toInt_inj.1) (fun _ _ => Int8.le_iff_toInt_le)
  (fun _ _ => Int8.lt_iff_toInt_lt) (fun _ _ => Int8.min_def) (fun _ _ => Int8.max_def)
instance : LinearOrder Int16 := .liftOwn Int16.toInt (fun _ _ => Int16.toInt_inj.1) (fun _ _ => Int16.le_iff_toInt_le)
  (fun _ _ => Int16.lt_iff_toInt_lt) (fun _ _ => Int16.min_def) (fun _ _ => Int16.max_def)
instance : LinearOrder Int32 := .liftOwn Int32.toInt (fun _ _ => Int32.toInt_inj.1) (fun _ _ => Int32.le_iff_toInt_le)
  (fun _ _ => Int32.lt_iff_toInt_lt) (fun _ _ => Int32.min_def) (fun _ _ => Int32.max_def)
instance : LinearOrder Int64 := .liftOwn Int64.toInt (fun _ _ => Int64.toInt_inj.1) (fun _ _ => Int64.le_iff_toInt_le)
  (fun _ _ => Int64.lt_iff_toInt_lt) (fun _ _ => Int64.min_def) (fun _ _ => Int64.max_def)
instance : LinearOrder UInt8 := .liftOwn UInt8.toNat (fun _ _ => UInt8.toNat_inj.1) (fun _ _ => UInt8.le_iff_toNat_le)
  (fun _ _ => UInt8.lt_iff_toNat_lt) (fun _ _ => UInt8.min_def) (fun _ _ => UInt8.max_def)

namespace Lang
/-- An atom is read back from the bits `bitsOf` gives. -/
theorem atomOfBits_bitsOf (a : QAtom) {t : QAtomicType} (h : a.type = t) (hg : t ≠ .general) :
    Column.atomOfBits t (Column.bitsOf a) hg = a := by
  subst h
  cases a <;> simp [Column.atomOfBits, Column.bitsOf, QAtom.type]
  rename_i x; cases x <;> rfl

theorem ascOrd_some (t : QAtomicType) (hg : t ≠ .general) : ∃ f, Kernel.ascOrd t = some f := by
  cases t <;> first | exact absurd rfl hg | exact ⟨_, rfl⟩

theorem bitsOf_u1 (a : QAtom) (h : a.type = .u1) : Column.bitsOf a < 2 := by
  cases a <;> simp [QAtom.type] at h <;> simp [Column.bitsOf] <;> split <;> decide

/-- `atomKey` is one to one on the atoms of a type that has an order code. -/
theorem atomKey_inj {a b : QAtom} {t : QAtomicType} (ha : a.type = t) (hb : b.type = t) (hg : t ≠ .general)
    (h : atomKey a = atomKey b) : a = b := by
  obtain ⟨f, hf⟩ := ascOrd_some t hg
  have key : ∀ x : QAtom, x.type = t → atomKey x = [(f (Column.bitsOf x)).toNat] := fun x hx => by
    unfold atomKey; rw [hx, hf]
  rw [key a ha, key b hb] at h
  have e := UInt64.toNat_inj.1 (List.singleton_inj.1 h)
  have := (Verify.ascOrd_atom hf hg (a := Column.bitsOf a) (b := Column.bitsOf b) fun ht => by
    subst ht; exact ⟨bitsOf_u1 a ha, bitsOf_u1 b hb⟩).1 e
  rwa [atomOfBits_bitsOf a ha hg, atomOfBits_bitsOf b hb hg] at this

end Lang

-- the carriers with no order of their own: their key order
instance : LinearOrder F32Bits :=
  .lift' (atomKeyAt .f32) fun x y h => QAtom.f32.inj (Lang.atomKey_inj (t := .f32) (a := .f32 x) (b := .f32 y) rfl rfl (by decide) h)
instance : LinearOrder F64Bits :=
  .lift' (atomKeyAt .f64) fun x y h => QAtom.f64.inj (Lang.atomKey_inj (t := .f64) (a := .f64 x) (b := .f64 y) rfl rfl (by decide) h)
instance : LinearOrder SymId :=
  .lift' (atomKeyAt .sym) fun x y h => QAtom.sym.inj (Lang.atomKey_inj (t := .sym) (a := .sym x) (b := .sym y) rfl rfl (by decide) h)

example : (inferInstance : LT Int64) = (inferInstance : LinearOrder Int64).toLT := by with_reducible_and_instances rfl
example : (inferInstance : LE Int8) = (inferInstance : LinearOrder Int8).toLE := by with_reducible_and_instances rfl
example : (inferInstance : Min UInt8) = (inferInstance : LinearOrder UInt8).toMin := by with_reducible_and_instances rfl
example : (inferInstance : Ord Int32) = (inferInstance : LinearOrder Int32).toOrd := by rfl
example : (inferInstance : DecidableEq Int16) = (inferInstance : LinearOrder Int16).toDecidableEq := by
  with_reducible_and_instances rfl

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
  | .vec n b => ⟨{l : List b.ElK.1 // l.length = n}, fun l => l.1.foldr (fun x k => 1 :: b.ElK.2 x ++ k) [0]⟩
  | .bag b => ⟨Multiset b.ElK.1, fun m => ((m.map b.ElK.2).sort (· ≤ ·)).foldr (fun x k => 1 :: x ++ k) [0]⟩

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
  | .vec n b => {l : List b.El // l.length = n}
  | .bag b => Multiset b.El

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
  | .atom .nat, x => [(x : Nat)]
  | .atom .general, _ => []
  | .prod a b, (x, y) => a.key x ++ b.key y
  | .arr b, xs => (xs : List b.El).foldr (fun x k => 1 :: b.key x ++ k) [0]
  | .sum a _, .inl x => 0 :: a.key x
  | .sum _ b, .inr y => 1 :: b.key y
  | .one, () => []
  | .fix F, l => (l.1 : List F.Sh.1).foldr (fun s k => 1 :: F.shKey s ++ k) [0]
  | .set b, s => (s.1 : List b.El).foldr (fun x k => 1 :: b.key x ++ k) [0]
  | .nonEmpty b, l => (l.1 : List b.El).foldr (fun x k => 1 :: b.key x ++ k) [0]
  | .vec _ b, l => (l.1 : List b.El).foldr (fun x k => 1 :: b.key x ++ k) [0]
  -- one key per bag: its members' keys in ascending order, keyed as an array of keys
  | .bag b, m => (((m : Multiset b.El).map b.key).sort (· ≤ ·)).foldr (fun x k => 1 :: x ++ k) [0]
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
  | .vec _ b => by rw [Obj.ElK, Obj.bridge b]; rfl
  | .bag b => by rw [Obj.ElK, Obj.bridge b]; rfl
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
  | .vec n b => ⟨List.replicate n b.dflt, by simp⟩
  | .bag _ => 0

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

/-- Read an `n`-tuple cell, using its default for a slice of another length. -/
def Obj.vecRd (n : Nat) (b : Obj) (l : List b.El) : (Obj.vec n b).El :=
  if h : l.length = n then ⟨l, h⟩ else Obj.dflt _

/-- The objects `PF` is read over: the unit and the two constructors `F(A)` is built with. -/
class Lang.PF.Ob (O : Type) where
  one : O
  prod : O → O → O
  sum : O → O → O

instance : Lang.PF.Ob Obj := ⟨.one, .prod, .sum⟩

/-- `F(σ)`: the position `X i` replaced by `σ i`, every other node its same-named object constructor. A `PF` under
    `Obj.fix` has every position the recursion place, read at one object (`fun _ => A`). Reducible as `Obj.El` is:
    v4.36 checks a simp lemma's argument types reducibly, so `α`'s `(F.app σ).El` must meet `(.sum A B).El`. -/
@[reducible] def Lang.PF.app {O : Type} [o : Lang.PF.Ob O] : {b : Bool} → Lang.PF O b → (Nat → O) → O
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
  | .nonEmpty b, n | .vec _ b, n | .bag b, n => (m : USize) × ColB o .i64 n × ColB o .i64 n × ValsB false b m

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
noncomputable def ColB.get : {o : Bool} → {t : QAtomicType} → {n : USize} → ColB o t n → Fin n.toNat → El t
  | false, _, _, x, i => Arr.get x i
  | true, _, _, x, i => (Opt.get x i).getD default

/-- An atom side's payload and rows by field notation: `x.enc`, `x.get i` on `x : Vals (.atom t) n` resolve to the `Arr`'s,
    as before `ValsB` (whose `ColB.enc`/`ColB.get` take an ownership a unifier cannot guess from `Vals`). -/
abbrev Vals.enc {t : QAtomicType} {n : USize} (x : Vals (.atom t) n) : Enc := Arr.enc (t := t) x

/-- See `Vals.enc`. -/
noncomputable abbrev Vals.get {t : QAtomicType} {n : USize} (x : Vals (.atom t) n) (i : Fin n.toNat) : El t := Arr.get (t := t) x i

/-- The position `k` clamped into `[0, m)`: the nearest position of a side of `m > 0` values. -/
def clampFin (k : Int64) (m : Nat) (h : 0 < m) : Fin m :=
  ⟨min (max k.toInt 0).toNat (m - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩

/-- The slice `[lo i, hi i)` of a payload of `m` rows read by `r`, clamped into `[0, m)`: the one reading of an `arr`
    cell, and of a `fix F` cell. -/
noncomputable def sliceRows {α : Type} {o : Bool} {n m : USize} (lo hi : ColB o .i64 n) (i : Fin n.toNat) (r : Fin m.toNat → α) :
    List α :=
  (List.finRange m.toNat).filterMap fun j =>
    if (ColB.get lo i).toInt ≤ (j.1 : Int) ∧ (j.1 : Int) < (ColB.get hi i).toInt then some (r j) else none

/-- Row `i` of a sum side read from the view of its columns: the band's `optEl`, or the summand the tag names. `ra`,
    `rb` read a summand's row, so `ValsB.row` and `Lang.PF.row` share this one reading of `SumCols`. -/
noncomputable def sumRowOf {va vb : USize → Type} {α β : Type} {n : USize} {bd : Option QAtomicType}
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
noncomputable def ValsB.row : {o : Bool} → {A : Obj} → {n : USize} → ValsB o A n → Fin n.toNat → A.El
  | _, .atom _, _, x, i => ColB.get x i
  | _, .prod _ _, _, x, i => (ValsB.row x.1 i, ValsB.row x.2 i)
  | _, .arr _, _, ⟨_, lo, hi, f⟩, i => sliceRows lo hi i (ValsB.row f)
  | _, .sum a b, _, s, i => sumRowOf Obj.optEl (fun x j => ValsB.row (o := true) (A := a) x j)
      (fun y j => ValsB.row (o := true) (A := b) y j) i (ValsB.view s)
  | _, .one, _, _, _ => ()
  | _, .fix F, _, ⟨_, lo, hi, _, f⟩, i => Obj.treeOf F (sliceRows lo hi i (Lang.PF.row f))
  | _, .set b, _, ⟨_, lo, hi, f⟩, i => Obj.setRd b (sliceRows lo hi i (ValsB.row f))
  | _, .nonEmpty b, _, ⟨_, lo, hi, f⟩, i => Obj.nonEmptyRd b (sliceRows lo hi i (ValsB.row f))
  | _, .vec k b, _, ⟨_, lo, hi, f⟩, i => Obj.vecRd k b (sliceRows lo hi i (ValsB.row f))
  | _, .bag _, _, ⟨_, lo, hi, f⟩, i => Multiset.ofList (sliceRows lo hi i (ValsB.row f))
/-- The shape row `i` of the columns `x` of `F`, as `ValsB.row` reads a `fix F` payload. -/
noncomputable def Lang.PF.row : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → Lang.PF.Cols o F n → Fin n.toNat → F.Sh.1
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

/-- The `n` elements of `e` decoded whole into 8-byte little-endian words by `Coc.decode` (word `k` is
    `Enc.raw .i64 n e`'s, `bitsAt_decode`): the one decode point of the run path. Approved by the owner where a column
    leaves the kernels whole: an exit handing it to Lean (`Arr.rowsImpl`, `Opt.rowsImpl`; RUNONLY §5.4), and a literal
    written back to source as its words (`Expand.atomE`, `Expand.optE`; 2026-12-05). -/
def Enc.words (e : Enc) (n : USize) : ByteArray := Kernel.Coc.decode (USize.ofNat32 8 (by decide)) e n

/-- Every row of `x` in position order, `Array.ofFn (ValsB.row x)`, as `Tab.toList` runs it: each column read once
    front to back. `ValsB.row` at an `arr` side scans all `m` payload values per row, reading `lo i` and `hi i` at
    each, which over all rows is `n * m` reads; here a row is the payload's slice `[lo i, hi i)`, the clamp
    `ValsB.row` applies, and a sum row indexes its side's rows by the clamped position. An atom column is decoded
    whole, once, into 8-byte words read back at `t` (`Enc.words`). -/
def Arr.rowsImpl {t : QAtomicType} {n : USize} (x : Arr t n) : Array (El t) :=
  let d := x.enc.words n
  Array.ofFn (n := n.toNat) fun i => t.ofBits (Column.bitsAt d (8 * i) 8)

/-- Every row of `x` as `t+1`: its null flags by one `kscan .null` (`nulMask`, which never refuses:
    `Opt.nulMask_ne_error`) read as `Arr.rowsImpl`, its words by `Enc.words`. -/
def Opt.rowsImpl {t : QAtomicType} {n : USize} (x : Opt t n) : Array (Option (El t)) :=
  match h : x.nulMask with
  | .ok m =>
    let fl := Arr.rowsImpl m; let d := x.enc.words n
    Array.ofFn (n := n.toNat) fun i => if fl[i]?.getD false then none else some (t.ofBits (Column.bitsAt d (8 * i) 8))
  | .error s => absurd h (Opt.nulMask_ne_error x s)

def ColB.rowsImpl : {o : Bool} → {t : QAtomicType} → {n : USize} → ColB o t n → Array (El t)
  | false, _, _, x => Arr.rowsImpl x
  | true, _, _, x => (Opt.rowsImpl x).map (·.getD default)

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
  | .opt h x => (Opt.rowsImpl x).map (optEl h)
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
  | _, .vec k b, _, ⟨_, lo, hi, f⟩ => (sliceRowsImpl (ValsB.rowsImpl f) lo hi).map (Obj.vecRd k b)
  | _, .bag _, _, ⟨_, lo, hi, f⟩ => (sliceRowsImpl (ValsB.rowsImpl f) lo hi).map Multiset.ofList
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

/-- The decoded word of row `i` is its raw word (`bitsAt_decode`), read back at `t` as `get` reads it. -/
theorem Arr.rowsImpl_eq {t : QAtomicType} {n : USize} (x : Arr t n) : Arr.rowsImpl x = Array.ofFn x.get := by
  refine congrArg Array.ofFn (funext fun i => ?_)
  by_cases hg : t = .general
  · subst hg; rfl
  obtain ⟨a, ha, -, hga⟩ := Arr.get_raw_atom x hg i
  rw [Enc.words, bitsAt_decode i.2, ha, Option.getD_some, hga, ofBits_atomOfBits]

/-- What `Arr.toList` runs as: the exit's one decode. -/
def Arr.toListImpl {t : QAtomicType} {n : USize} (x : Arr t n) : List (El t) := (Arr.rowsImpl x).toList

/-- The elements in position order. The body is the specification; the compiler runs `toListImpl` (`toList_csimp`). -/
noncomputable def Arr.toList {t : QAtomicType} {n : USize} (x : Arr t n) : List (El t) := List.ofFn x.get

/-- `toList` is `toListImpl`, by `Arr.rowsImpl_eq`: proved, where `implemented_by` was trusted. -/
@[csimp] theorem Arr.toList_csimp : @Arr.toList = @Arr.toListImpl := by
  funext t n x; simp only [Arr.toList, Arr.toListImpl, Arr.rowsImpl_eq, Array.toList_ofFn]

/-- `Arr.rowsImpl_eq` off the nulls, whose flags are `isNul` (`Opt.nulMask_get`), as `Opt.read_sound` splits. -/
theorem Opt.rowsImpl_eq {t : QAtomicType} {n : USize} (x : Opt t n) : Opt.rowsImpl x = Array.ofFn x.get := by
  unfold Opt.rowsImpl
  split
  · rename_i m hm
    refine congrArg Array.ofFn (funext fun i => ?_)
    have hfl : (Arr.rowsImpl m)[i]?.getD false = x.isNul i := by
      rw [Arr.rowsImpl_eq]; simp [Opt.nulMask_get x hm i]
    simp only [hfl, Opt.get_eq]
    cases hn : x.isNul i
    · have hb := (Opt.isNul_eq_false x i).1 hn
      simp only [Bool.false_eq_true, if_false]
      by_cases hg : t = .general
      · subst hg; rfl
      obtain ⟨a, ha, -, hga⟩ := Enc.get_raw_atom x.wf hg i hb
      rw [Enc.words, bitsAt_decode i.2, ha, Option.getD_some]
      cases t <;> first | exact absurd rfl hg | exact congrArg some (hga.trans (ofBits_atomOfBits _ hg)).symm
    · rfl
  · rename_i s hs; exact absurd hs (Opt.nulMask_ne_error x s)

theorem ColB.rowsImpl_eq {o : Bool} {t : QAtomicType} {n : USize} (x : ColB o t n) :
    ColB.rowsImpl x = Array.ofFn (ColB.get x) := by
  cases o
  · exact Arr.rowsImpl_eq x
  · simp only [ColB.rowsImpl, Opt.rowsImpl_eq]; ext i <;> simp [ColB.get]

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
  | opt h x => simp only [sumRowsOf, Opt.rowsImpl_eq]; ext i <;> simp [sumRowOf]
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
  | _, .nonEmpty b, _, ⟨m, lo, hi, f⟩ | _, .vec _ b, _, ⟨m, lo, hi, f⟩ | _, .bag b, _, ⟨m, lo, hi, f⟩ => by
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
noncomputable def toArray (R : Tab k v) : Array (k.El × v.El) := Array.ofFn fun i => (R.key.row i, R.val.row i)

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
noncomputable def toList (R : Tab k v) : List (k.El × v.El) := List.ofFn fun i => (R.key.row i, R.val.row i)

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

/-! ## Sanity checks on small literal columns -/

section Checks

open Rel.Column

/-- `Enc.WF` of a literal payload at a literal `USize` count: `decide` cannot reduce `USize.toNat` of a
    numeral, so the count is read as a `Nat` numeral first. -/
macro "wf_lit" : tactic => `(tactic| (unfold Enc.WF; simp only [USize.reduceToNat, QAtomicType.width]; decide))
/-- `Enc.NoMin` of a literal long column, through its words (`wordsFoR_closed`): `decide` does not reduce the
    encoder. -/
theorem Enc.noMin_longs {xs : List Int64} {n : USize} (h : (packLongs xs).size = 8 * n.toNat) (hn : n.toNat = xs.length)
    (hx : ∀ x ∈ xs, x.toUInt64 ≠ 0x8000000000000000) : Enc.NoMin .i64 n (Arr.ofBytes .i64 (packLongs xs) h).enc := by
  have h8 : (QAtomicType.i64.width.getD 0).toUSize = USize.ofNat32 8 (by decide) := USize.toNat_inj.mp (by
    rcases System.Platform.numBits_eq with h | h <;> simp [QAtomicType.width, h])
  have e : (Arr.ofBytes .i64 (packLongs xs) h).enc = Kernel.wordsFoR (xs.map Int64.toUInt64).toArray := by
    show Kernel.Coc.encode _ (packLongs xs) = _
    rw [h8]; simp [Kernel.wordsFoR, packLongs, List.foldl_map]; rfl
  intro i _ _ hr
  rw [e, (Verify.wordsFoR_closed _ (by simpa using hn)).2.1] at hr
  have hm := Array.mem_of_getElem? hr
  simp only [List.mem_toArray, List.mem_map] at hm
  obtain ⟨x, hm, he⟩ := hm
  exact hx x hm he
/-- The size side of `Arr.ofBytes .i64 (packLongs xs)` at a literal count. -/
macro "longs_lit" : tactic => `(tactic| (rw [packLongs_size]; simp [QAtomicType.width]))
/-- A literal count below `2³²` fits a `USize` on every platform (`USize.le_size`). -/
macro "fits_lit" : tactic => `(tactic| (refine Nat.lt_of_lt_of_le ?_ USize.le_size; simp))

private def l3 : Arr .i64 3 := Arr.ofBytes .i64 (packLongs [7, -1, 42]) (by longs_lit)
#guard l3.toList == [7, -1, 42]

private def bs : Arr .u1 3 := Arr.bools 3 fun i => i != 1
#guard bs.toList == [true, false, true]

-- `Arr.read` through the kernels answers `toList`'s decode, at a long, a boolean and a column of two blocks
#guard (List.ofFn fun i => (l3.read i).toOption) == l3.toList.map some
#guard (List.ofFn fun i => (bs.read i).toOption) == bs.toList.map some


-- `Tab.toList` on an `arr` side whose slices are in range, past the payload and negative, and a dense `sum` side.
private def ta : Tab .long (.arr .long) := ⟨3, l3, ⟨4, Arr.ofBytes .i64 (packLongs [0, 2, -5]) (by longs_lit),
  Arr.ofBytes .i64 (packLongs [2, 9, 0]) (by longs_lit), Arr.ofBytes .i64 (packLongs [10, 20, 30, 40]) (by longs_lit)⟩⟩
private def tsum : Tab .long (.sum .long .long) :=
  ⟨3, l3, ⟨bs, Opt.mk (n := 3) (Arr.ofBytes .i64 (packLongs [0, 6, 0]) (by longs_lit)).enc (Arr.wf _)
    (Enc.noMin_longs _ (by simp) (by simp [← UInt64.toBitVec_inj])),
  Opt.mk (n := 3) (Arr.ofBytes .i64 (packLongs [9, 0, 9]) (by longs_lit)).enc (Arr.wf _)
    (Enc.noMin_longs _ (by simp) (by simp [← UInt64.toBitVec_inj]))⟩⟩
#guard (ta.toList : List (Int64 × List Int64)) == [(7, [10, 20]), (-1, [30, 40]), (42, [])]
#guard (tsum.toList : List (Int64 × Sum Int64 Int64)) == [(7, .inr 9), (-1, .inl 6), (42, .inr 9)]
-- on a multi-block `foR` side (`Arr.ofFn` encodes), with an `arr` of it
private def big (d : Nat) : Arr .i64 1100 := Arr.ofFn .i64 1100 fun i => (i.1 * 7 % 1000 + d).toUInt64
private def tbig : Tab .long (.arr .long) := ⟨1100, big 0, ⟨1100, big 0, big 3, big 5⟩⟩
#guard (List.ofFn fun i => ((big 3).read i).toOption) == (big 3).toList.map some
-- row `i` of `tbig` is `big 0` at `i` and the slice `[big 0 i, big 3 i)` of the payload `big 5`
#guard (tbig.toList : List (Int64 × List Int64)) == (List.range 1100).map fun i =>
  let w (d j : Nat) := j * 7 % 1000 + d
  (Int64.ofNat (w 0 i), (((List.range 1100).take (w 3 i)).drop (w 0 i)).map fun j => Int64.ofNat (w 5 j))


end Checks


end Rel

namespace Rel.Alg
open Rel.Kernel

/-- A literal long column, `Coc.encode`d where it is built (`Arr.ofBytes`), its count `xs.length` proved by
    `packLongs_size`; it runs where the count fits a `USize`. -/
def col (xs : List Int64) : Arr .i64 xs.length.toUSize :=
  need (xs.length < USize.size) (fun _ => s!"col: {xs.length} longs do not fit a USize")
    (fun _ => Arr.ofBytes .i64 ⟨Array.replicate (8 * xs.length.toUSize.toNat) 0⟩ Array.size_replicate) fun h =>
  Arr.ofBytes .i64 (packLongs xs) (show _ = 8 * _ by rw [packLongs_size, USize.toNat_ofNat_of_lt' h])

/-- The null long. -/
def nul : Int64 := Int64.minValue

end Rel.Alg
