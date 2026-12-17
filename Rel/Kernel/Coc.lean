module

public import Rel.Kernel.Value

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Kernel.Coc` the Rel kernels reach; `Rel.Kernel.Coc` imports it. -/


namespace Rel.Kernel.Coc

/-- Element `i` of a dense payload of `w`-byte elements as the value q holds, `Column.sext` of its bits; `toUInt64` of
it is the `int64_t` a block minimum is stored as. The encoder orders and subtracts keys as `Int64`, so no key is a `Nat`
past a machine word. -/
def keyAt (w : Nat) (x : ByteArray) (i : Nat) : Int64 := Rel.Column.sext w (Rel.Column.bitsAt x (i * w) w)

/-- The `w`-byte type's q null word, which the metadata trailer records (`own::fit` checks it); no block sum skips
it, since a null is a flagged block's residual 0 and nothing else. As the raw bits `Column.foRBits` answers, q's null is the
bottom of a signed type's range: the `w`-byte pattern with only its top bit set, sign-extended. One byte has none —
`byte` and `char` are q's unsigned pair — and takes `Int64.minValue`, which no zero-extended byte is; `COC_NUL`
in `rust/src/coc.rs` is the same choice for the same reason. -/
def sumNul (w : Nat) : UInt64 :=
  if w = 1 then Int64.minValue.toUInt64 else (Rel.Column.sext w ((1 : UInt64) <<< (8 * w - 1).toUInt64)).toUInt64

/-- The lesser of two keys in a column's order: unsigned where `u` (a `nat` column, Architecture 6′), signed otherwise.
The writer compares no other way: residuals and widths are differences, the same bits in either order. -/
def least (u : Bool) (a b : Int64) : Int64 := if u then (if a.toUInt64 ≤ b.toUInt64 then a else b) else min a b

/-- The greater of two keys in `least`'s order. -/
def most (u : Bool) (a b : Int64) : Int64 := if u then (if a.toUInt64 ≤ b.toUInt64 then b else a) else max a b

/-- A key's rank in the order that starts at `c`: its distance up from `c`, read unsigned. The signed order starts at
`Int64.minValue`, the unsigned (a `nat` column) at `0` (`ordBot`), and a flagged block's at the forbidden word `z`. -/
def rank (c k : Int64) : Nat := (k - c).toUInt64.toNat
/-- The bottom of a column's order: `0` unsigned (`u`, a `nat` column), `Int64.minValue` signed. -/
def ordBot (u : Bool) : Int64 := if u then 0 else Int64.minValue

/-- Block `b`, of `B` elements, of a payload of `n` `w`-byte elements: its minimum key, in `least u`'s order, its maximum key, the sum of
all its elements (a block reaching here holds no null, so every element is a value), and the residual width the extremes' difference over the column's `step` needs. The extreme
folds are seeded with the block's first element rather than with an identity, which is what makes them
total without a bound on `b` — an out-of-range block reads zeros through `bitsAt` and answers a width
of 0 instead of an empty minimum; the sum is seeded with `0`, which is what an empty block sums to.

The sum is here and not in a pass of its own because it is the same walk of the same block, which is
what makes it free in `rust/src/coc.rs`'s `encode_meta` too. -/
def blockOf (B : Nat) (step : UInt64) (w n b : Nat) (x : ByteArray) (u : Bool := false) : Int64 × Int64 × UInt64 × Nat :=
  let lo := b * B
  let ks := (Array.range (min (lo + B) n - lo)).map fun j => keyAt w x (lo + j)
  let mn := ks.foldl (least u) (keyAt w x lo)
  let mx := ks.foldl (most u) (keyAt w x lo)
  let s := ks.foldl (init := (0 : UInt64)) fun acc k => acc + k.toUInt64
  (mn, mx, s, Rel.Column.widthFor ((mx - mn).toUInt64.toNat / step.toNat))

/-- One block's residual bytes from the residuals themselves, laid out the way `Column.resAt` reads
them back: residual `j`'s low `w` bits at bits `[j * w, j * w + w)` of a little-endian bit stream,
byte `k` being the OR of the residuals whose fields it overlaps, shifted into place.

A block of `B` elements always occupies `B * w / 8` bytes even when it holds fewer than `B`, so a block
start is a prefix sum of the widths and is always a multiple of eight. The elements past the count
are encoded as a residual of 0 — `rust/src/coc.rs` reaches the same bytes by leaving its zeroed buffer
alone.

The bytes are one mapped list made an array once, not `B * w / 8` pushes: a push is `List.concat` to `decide`, so
the kernel built a block's pack in quadratic terms — 8 GB for one block at width 16, whatever the element count. -/
def packRes (B w : Nat) (res : Nat → UInt64) : ByteArray :=
  if w = 0 then ByteArray.empty else
  ⟨((List.range (B * w / 8)).map fun k =>
    (List.range' (8 * k / w) ((8 * k + 7) / w + 1 - 8 * k / w)).foldl (init := (0 : UInt8)) fun b j =>
      b ||| ((res j).toNat % 2 ^ w * 2 ^ (j * w) / 2 ^ (8 * k)).toUInt8).toArray⟩

/-- What `packRes` runs as: field `j`'s bits `m` (cut by `Column.ones`) moved into byte `k` by one word shift, where the
spec's `2 ^ (j * w)` and `2 ^ (8 * k)` are GMP numbers from the eighth byte on. -/
def packResImpl (B w : Nat) (res : Nat → UInt64) : ByteArray :=
  if w = 0 then ByteArray.empty else
  ⟨((List.range (B * w / 8)).map fun k =>
    (List.range' (8 * k / w) ((8 * k + 7) / w + 1 - 8 * k / w)).foldl (init := (0 : UInt8)) fun b j =>
      b ||| (let m := res j &&& Rel.Column.ones w; let s := j * w
        if 8 * k ≤ s then (if s - 8 * k < 8 then (m <<< (s - 8 * k).toUInt64).toUInt8 else 0)
        else if 8 * k - s < 64 then (m >>> (8 * k - s).toUInt64).toUInt8 else 0)).toArray⟩

private theorem fieldByte_eq (w s k : Nat) (v : UInt64) :
    (v.toNat % 2 ^ w * 2 ^ s / 2 ^ (8 * k)).toUInt8 =
      (let m := v &&& Rel.Column.ones w
       if 8 * k ≤ s then (if s - 8 * k < 8 then (m <<< (s - 8 * k).toUInt64).toUInt8 else 0)
       else if 8 * k - s < 64 then (m >>> (8 * k - s).toUInt64).toUInt8 else 0) := by
  have hm : (v &&& Rel.Column.ones w).toNat = v.toNat % 2 ^ w := by
    rw [UInt64.toNat_and, Rel.Column.ones_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < 64
    · simp [ht, Bool.and_comm]
    · have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ t)))
      simp [this]
  have hlt : (v &&& Rel.Column.ones w).toNat < 2 ^ 64 := UInt64.toNat_lt _
  rw [← hm]
  generalize v &&& Rel.Column.ones w = m at hlt ⊢
  apply UInt8.toNat_inj.1
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  split
  · obtain ⟨d, rfl⟩ : ∃ d, s = 8 * k + d := ⟨s - 8 * k, by omega⟩
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (8 * k)), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.add_sub_cancel_left]
    split
    · have hs : (d.toUInt64).toNat % 64 = d := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftLeft, hs, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]
    · obtain ⟨e, rfl⟩ : ∃ e, d = 8 + e := ⟨d - 8, by omega⟩
      rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm, ← Nat.mul_assoc, Nat.mul_mod_left]; rfl
  · obtain ⟨d, hd⟩ : ∃ d, 8 * k = s + d := ⟨8 * k - s, by omega⟩
    rw [hd]
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.add_sub_cancel_left]
    split
    · have hs : (d.toUInt64).toNat % 64 = d := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow]
    · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl

@[csimp] theorem packRes_eq_packResImpl : @packRes = @packResImpl := by
  funext B w res; unfold packRes packResImpl; simp only [fieldByte_eq]

/-- The metadata of the blocks `(base, maxv, bsum, width)` describe, in the five sections and the
trailer `QLean/Value.lean` lays out. `off` is the prefix sum of `2 ^ lg * width / 8` rather than anything
carried over, because that is what `Column.blockStarts` recomputes — copying an argument's offsets
would let the metadata and the denotation drift. `rust/src/coc.rs`'s `coc_offsets` is the same prefix sum.

`nul`, `sumn` and `lg` are the trailer: the type's null word (`sumNul`; no sum skips it), the count they were taken at and
the block size's logarithm, `2 ^ lg` elements a block. No Rust
reader checks the trailer (`Meta::new` reads only `lg`): the readers trust the writer's `bsum` and `maxv`, and only
`own::fit` enforces anything of the trailer (`sumn = n`, `sumnul` the type's null). A caller that has no sums to offer
passes `0` and `0`, and the writer-side readers (`Col::coc`, `movable`) reject such a column; a column mapped from disk
must carry the writer's trailer. `step` (`Column.stepAt`) is last,
so that adding it moved no offset. -/
def foRMeta (lg : Nat) (nul : UInt64) (sumn : Nat) (bs : Array (UInt64 × UInt64 × UInt64 × Nat)) (step : UInt64) :
    ByteArray :=
  (bs.foldl (init := ByteArray.empty) fun acc b => Rel.Column.pushBits acc b.1 8)
    ++ (bs.foldl (init := ByteArray.empty) fun acc b => Rel.Column.pushBits acc b.2.1 8)
    ++ (bs.foldl (init := (ByteArray.empty, 0)) fun (acc, pos) b =>
          (Rel.Column.pushBits acc pos.toUInt64 8, pos + 2 ^ lg * (b.2.2.2 % 128) / 8)).1
    ++ (bs.foldl (init := ByteArray.empty) fun acc b => Rel.Column.pushBits acc b.2.2.1 8)
    ++ Rel.Column.pushBits (Rel.Column.pushBits (Rel.Column.pushBits ByteArray.empty nul 8) sumn.toUInt64 8)
        lg.toUInt64 8
    ++ (bs.foldl (init := ByteArray.empty) fun acc b => acc.push b.2.2.2.toUInt8)
    ++ Rel.Column.pushBits ByteArray.empty step 8

/-- Block `b`, of `B` elements, of a nullable column (`1+atom`, owner decision K) where it holds a null: `x` its `n`
`w`-byte elements, row `i` the null where `Column.bitAt nul i`. Its values are the keys of the other rows less
`z` (`Int64.minValue`, a `nat` column's `2^64 - 1`): a nullable column holds no non-null such word (`Enc.NoMin`), and its writers refuse it (`wordsOpt`). Maximum and sum
are over the values; the sum skips exactly the null rows, so it is `base·k + Σr` (`Verify.blockSum_eq`). The base is the
least value in `u`'s order (`least`) less one, so every residual is at least 1 and the null is residual 0 (`0` where there is no value); the width
byte is `widthFor` of the maximum less the base over `step`, plus `nulAt`'s bit 7. -/
def nulBlock (B : Nat) (step : UInt64) (w n b : Nat) (x nul : ByteArray) (u : Bool := false)
    (z : Int64 := Int64.minValue) : Int64 × Int64 × UInt64 × Nat :=
  let lo := b * B
  let ks := (((Array.range (min (lo + B) n - lo)).filter fun j => !Rel.Column.bitAt nul (lo + j)).map
    fun j => keyAt w x (lo + j)).filter (· != z)
  let mn := ks.foldl (least u) (ks.getD 0 0)
  let mx := ks.foldl (most u) (ks.getD 0 0)
  let s := ks.foldl (init := (0 : UInt64)) fun acc k => acc + k.toUInt64
  let f := if ks.isEmpty then mn else mn - 1
  (f, mx, s, 128 + Rel.Column.widthFor ((mx - f).toUInt64.toNat / step.toNat))

/-- The writer's block step, block `b` of `n` `w`-byte elements at blocks of `2 ^ lg`, row `i` null where
`Column.bitAt nul i`: `(base, max, sum, frame, width byte)`. A block holding a null is `nulBlock`'s, its frame its base
(below its least value, not equal to it);
any other is `blockOf`'s extremes, sum and width with the minimum as frame, so no key lies outside it (owner decision T:
no patches), its width at least `wd` (at most 64): a writer that lays the block out before its rows are computed
(`Sink::direct` on a bound, `kscanFloor`) may make it wider than its keys need. Which blocks reserve residual 0 for the
null is decided here and nowhere else. -/
def planBlock (lg : Nat) (step : UInt64) (w n : Nat) (x nul : ByteArray) (b : Nat) (u : Bool := false)
    (z : Int64 := Int64.minValue) (wd : Nat := 0) : Int64 × Int64 × UInt64 × Int64 × Nat :=
  let lo := b * 2 ^ lg
  if (Array.range (min (lo + 2 ^ lg) n - lo)).any fun j => Rel.Column.bitAt nul (lo + j) then
    let (mn, mx, s, d) := nulBlock (2 ^ lg) step w n b x nul u z
    (mn, mx, s, mn, d)
  else
  let (mn, mx, s, d) := blockOf (2 ^ lg) step w n b x u
  (mn, mx, s, mn, max d (min wd 64))

/-- `encode` at blocks of `2 ^ lg` elements: the model every theorem about the encoder is stated
over, at any `lg` the layout admits, `6 .. 16`. `encode` is this at `Column.lgEnc`. The one writer of null and non-null
columns: `nul` the bitmap of the null rows (a bit past it is `0`), empty for a column with none.

Block `b` is `planBlock`'s base, frame `f` and width byte `d` (its residual width `d % 128`): a null row takes residual 0,
so the null is tested on the block (`Column.foRNul`) and never decoded, and so does the forbidden word `z` in a flagged block
(tested by its key; only a caller that skipped `wordsOpt`'s check gets here); every other row is its key less `f`, over
`step`, at `d` bits. The residual reads back (`Verify.foROpt_encode`) where `step` divides the differences of each
block's keys and is 1 if a row is null. `crate/src/enc.rs`'s `for_meta`, `nul_meta` and their packs write the same
bytes. `u` orders the keys unsigned (a `nat` column), `z` its forbidden word; both default to the signed column's.
`wd[b]` is block `b`'s least width (`planBlock`'s `wd`, 0 past `wd`): empty for every writer but `kscanFloor`'s. -/
def encodeAt (lg : Nat) (step : UInt64) (width : USize) (x : ByteArray) (nul : ByteArray := .empty) (u : Bool := false)
    (z : Int64 := Int64.minValue) (wd : Array Nat := #[]) : ByteArray × ByteArray :=
  let w := width.toNat
  let n := x.size / w
  -- the block size once as a shift, not a `2 ^ lg` at every element
  let B := 1 <<< lg
  let blk := fun b => planBlock lg step w n x nul b u z (wd.getD b 0)
  let bs := (Array.range ((n + B - 1) / B)).map blk
  -- every per-element read of a plan goes to `bs`, never `blk`: each `blk` call rereads the whole block
  let pack := (bs.foldl (init := (ByteArray.empty, 0)) fun (acc, b) (_, _, _, f, d) =>
    let lo := b * B
    (acc ++ packRes B (d % 128) fun j =>
      if lo + j < n && (Rel.Column.bitAt nul (lo + j) || 128 ≤ d && keyAt w x (lo + j) == z) then 0 else
      (if lo + j < n then keyAt w x (lo + j) - f else 0).toUInt64 / step,
      b + 1)).1
  (foRMeta lg (sumNul w) n (bs.map fun (mn, mx, s, _, d) => (mn.toUInt64, mx.toUInt64, s, d)) step, pack)

/-- A dense payload of `width`-byte elements as its `foR` column: where every producer of a fixed-width column
(a literal, `ofAtoms`, `blank`, a kernel's answer) enters the one encoding.

The obligation is `Column.atoms t (.foR n metadata pack) = Column.atoms t (.bytes x)` — encoding is a
choice of representation and owes nothing else, which is why the C comment on `qlean_coc_encode_i64`
states the round trip and not the bytes. No block is patched, so a `u1` column built
at width 1 (`Arr.bools`) is the bitmap `bools` lays out; a kernel's `u1` answer is 8-byte words (`kscan`), and the
`u1` readers take both.

`width` is `QAtomicType.width`, and only 1, 2, 4 and 8 are legal: the kernels are instantiated at
those four element types, `Column.encode` below refuses everything else, and the Rust stops rather than
answering an empty pair, which would drop a column's contents silently; an allocation that fails stops the same
way, naming the bytes, because this type has no error to answer. `nul` is `encodeAt`'s: the bitmap of the
null rows, empty for a column with none. `step` is the column's (`Column.stepAt`), 1 unless the caller knows a
common divisor of each block's key differences; the Rust stops at a `step` outside `1 .. 2^63`, and at a `step` above 1 with a null row (a flagged block's base is its
minimum less one, which no step above 1 keeps clear of the null's residual 0; `Verify.foROpt_encode` is step 1), and at a key that is not
its block's minimum plus a multiple of `step` (the residual `(key - min) / step` would read back as another key; the Lean
body leaves this to the caller, the Rust names the row). -/
@[extern "qlean_coc_encode"]
def encode (width : USize) (x : @& ByteArray) (nul : @& ByteArray := .empty) (step : UInt64 := 1) (u : Bool := false)
    (z : Int64 := Int64.minValue) : Enc :=
  let p := encodeAt Rel.Column.lgEnc step width x nul u z
  .foR p.1 p.2

/-- The `u1` Frame of Reference column of the `n` booleans `p` at width 1: `encodeAt` of their 0/1 bytes, so a mixed
block's residuals are its bitmap at width 1 and an all-0 or all-1 block is width 0 at base 0 or 1 with no residual.
The extern `encode` at width 1 writes the same bytes: `Arr.bools` runs that. -/
def bools (n : Nat) (p : Nat → Bool) : ByteArray × ByteArray :=
  encodeAt Rel.Column.lgEnc 1 (USize.ofNat32 1 (by decide)) (Rel.Column.packIds 8 n fun i => (p i).toNat)

/-- The first `n` bits of the bitmap `b` as the `u1` column `bools` lays out, a bit past `b` being `0`: the writer a
kernel whose answer is a bitmap hands it to, so no boolean answer is a bitmap `Enc`. -/
def boolsOf (n : USize) (b : @& ByteArray) : ByteArray × ByteArray := bools n.toNat (Rel.Column.bitAt b)


/-- Whether `(md, pk)` holds `n` elements in the form the writers lay out: one block per started `blk`
elements, a pack that ends where its last block's residuals do, and no width past 64. A column mapped from a file or
built by hand can satisfy `Column.WF` without it, and a kernel that moves blocks or residuals whole
claims only where this holds: a block past the count would be carried into the answer, and a short
pack would put the next part's residuals in its place. `Verify.foRStd_iff` is `Verify.FoRWF`,
`Verify.foRWF_encodeAt` that `encode` establishes it. -/
def foRStd (n : USize) (md pk : ByteArray) : Bool :=
  Rel.Column.nblk md == (n.toNat + Rel.Column.blk md - 1) / Rel.Column.blk md
    && pk.size == Rel.Column.blockStart md (Rel.Column.nblk md)
    && (List.range (Rel.Column.nblk md)).all fun b => Rel.Column.widthAt md b ≤ 64

/-- The elements as raw bits. Every specification below is a fold over this, `decode` included, so it
is the one place that mentions `base`, the block starts and the residual layout. -/
def elems (metadata pack : ByteArray) (n : USize) : List UInt64 :=
  let starts := Rel.Column.blockStarts metadata
  (List.range n.toNat).map (Rel.Column.foRBits metadata pack starts)

/-- The dense payload an encoded column denotes: `n` little-endian `width`-byte elements, the `i`th
being `foRBits` truncated to that width. This is the inverse of `encode`, and the entry every kernel
family outside this file reaches a `.foR` column through — an elementwise or a sort or a search kernel
is written over dense bytes, and an encoded argument is decoded once and handed to it. Two whole-vector
C calls, which is what `PLAN.ckernel.md` §3.1 permits; what it bans is a per-element extern.

`Column.dense` does not go through this, and neither does the `roundTrips` guard in
`QLean/Kernel/Test.lean`. That guard exists to hold the C encoder against the *Lean* reader, and
routing it through a C decoder would turn it into C against C. A `pos` column's element `i` is `i`. -/
@[extern "qlean_coc_decode"]
def decode (width : USize) (e : @& Enc) (n : USize) : ByteArray :=
  (match e with
    | .foR metadata pack => elems metadata pack n
    | .pos => (List.range n.toNat).map Nat.toUInt64).foldl (init := ByteArray.empty) fun acc v =>
    Rel.Column.pushBits acc v width.toNat

/-- The six verbs, in the order `rust/src/coc.rs` switches on. A Lean enumeration is passed to C as a
`uint8_t` in constructor order, so this list and the one in `rust/src/coc.rs` are the same list and cannot be
reordered apart. -/
inductive Over
  | add | mul | lesser | greater | all | any
  deriving DecidableEq, Repr, Inhabited

/-- Whether the fold runs over `"b"$x` rather than over the elements themselves. This is also why
`all` and `any` are the two that do not skip `0N`: `"b"$0N` is `1b`, so the cast has already turned
the null into an ordinary `1` before the fold sees it, and there is nothing left to skip. -/
def Over.boolCast : Over → Bool
  | .all | .any => true
  | _ => false

/-- What q answers when the fold sees no element at all, at the element type `nul` is the null of.
`min` seeds with that type's `0W` and `max` with its `-0W`: measured, `min 0#0h` is `0Wh` and
`max 0#0h` is `-0Wh`, and the same at `int` and `long`. `~nul` is `0W` at every width — the null
being the minimum of the type, its complement is the maximum — and is written that way rather than
`-nul - 1`, which overflows at `long`. -/
def Over.seed (op : Over) (nul : Int64) : Int64 :=
  match op with
  | .add => 0
  | .mul => 1
  | .lesser => ~~~nul
  | .greater => nul + 1
  | .all => 1
  | .any => 0

/-- One step of the fold. `add` and `mul` wrap at 64 bits, which both paths have to do and agree on
where: on a timestamp column `1024 * base` overflows `Int64` on the very first block, so bit-exactness
is the right demand rather than an approximate one, and it is q's own semantics for a long sum. -/
def Over.step : Over → Int64 → Int64 → Int64
  | .add, acc, x => acc + x
  | .mul, acc, x => acc * x
  | .lesser, acc, x => if acc < x then acc else x
  | .greater, acc, x => if x < acc then acc else x
  | .all, acc, x => if x != 0 then acc else 0
  | .any, acc, x => if x != 0 then 1 else acc

/-- `nul` is the **element type's** null and not always `Int64.minValue`: the encoded form holds a
short column's elements sign-extended, so its null is `-32768` there and the fold has to skip that.
The block structure carries over unchanged — a block holds a null exactly when its minimum is one,
and inside such a block an element is null exactly when its residual is zero — because the null is
still the smallest value the type has. -/
def over (op : Over) (nul : Int64) (metadata : @& ByteArray) (pack : @& ByteArray)
    (n : USize) : Int64 :=
  (elems metadata pack n).foldl (init := op.seed nul) fun acc v =>
    let x := v.toInt64
    if !op.boolCast && x == nul then acc else op.step acc x









end Rel.Kernel.Coc

namespace Rel.Column



end Rel.Column

namespace Rel.Enc
open Column

/-- The payload as dense bytes, decoded once from its blocks, and `none` at a type whose payload is not fixed-width:
the form a kernel family outside this file that has not yet been rewritten over blocks reads. -/
def bytesOf (t : QAtomicType) (n : USize) (e : Enc) : Option ByteArray :=
  -- a `pos` column is a long since `Enc.WF` admits it (decision M)
  (match e, t with | .foR .., _ | .pos, .i64 => t.width | _, _ => none).map fun (w : Nat) =>
    Rel.Kernel.Coc.decode w.toUSize e n
end Rel.Enc

namespace Rel.Kernel

/-- `n` bits from `f`, packed LSB first with the tail of the last byte left zero, because
trailing set bits make two equal boolean vectors compare unequal under
`~`. One definition for the bit-payload kernels (four in `Structural`, `bitsOfFoR`
here), which differ only in `f`. -/
def packOf (n : Nat) (f : Nat → Bool) : ByteArray :=
  (List.range ((n + 7) / 8)).foldl (init := ByteArray.empty) fun acc k =>
    acc.push ((List.range 8).foldl (init := (0 : UInt8)) fun byte t =>
      if k * 8 + t < n && f (k * 8 + t) then byte ||| (1 <<< t.toUInt8) else byte)

/-- A boolean `foR` (`u1`) as a bitmap: bit `i` is element `i`'s low bit, which is what
`Enc.raw` reads at a boolean, and a row past the blocks is `0`. The C copies a width-1, frame-0 block's residual
words whole — they already are its bitmap — and builds any other block in one block of L1 scratch. -/
def bitsOfFoR (metadata pack : @& ByteArray) (n : USize) : ByteArray :=
  let starts := Column.blockStarts metadata
  packOf n.toNat fun i =>
    i < Column.blk metadata * Column.nblk metadata && (Column.foRBits metadata pack starts i).toNat % 2 == 1

/-- A boolean payload as its bitmap, whichever of the two forms `Enc.WF .u1` admits it is in (a `u1` `foR`
through `bitsOfFoR`); `none` at any other type or form. The one boolean read every bitmap consumer goes through,
here below `Elementwise` so that its operand readers take a boolean through it too. -/
def boolBits (t : QAtomicType) (n : USize) (e : Enc) : Option ByteArray :=
  match t, e with
  | .u1, .foR m p => some (bitsOfFoR m p n)
  | _, _ => none

end Rel.Kernel

namespace Rel

namespace Enc
open Column

/-- `n` elements of `t`, all zero bits, for every `n`: the value a failed `need`'s model answers. It
needs no bound because a replicated array has the size asked for. Here, after `Coc.bools`, because a
boolean is a `u1` `foR`. -/
def blank (t : QAtomicType) (n : USize) : Enc :=
  match t, t.width with
  | .u1, _ => .foR (Kernel.Coc.bools n.toNat fun _ => false).1 (Kernel.Coc.bools n.toNat fun _ => false).2
  | _, some w => Kernel.Coc.encode w.toUSize ⟨Array.replicate (n.toNat * w) 0⟩
  | _, none => default

/-- The payload holding exactly these atoms at `t`, count `as.size`, or `none` if one of them is not
at `t`. Only the payload, because the header is the caller's arguments: `.vector t as.size e none`.
The caller decides what a mismatch means — `Eval.vectorOf` answers with a general list, which is q's
own behaviour — so this never coerces. -/
def ofAtoms (t : QAtomicType) (as : Array QAtom) (h : t ≠ .general := by first | decide | assumption) :
    Option (Enc) :=
  if as.all (·.type == t) then match t with
    | .general => absurd rfl h
    | .u1 => some (.foR (Kernel.Coc.bools as.size fun i => (as[i]?.map boolOf).getD false).1
        (Kernel.Coc.bools as.size fun i => (as[i]?.map boolOf).getD false).2)
    | t => match t.width with
      | some w =>
        some (Kernel.Coc.encode w.toUSize (as.foldl (init := ByteArray.emptyWithCapacity (as.size * w))
          fun acc a => pushBits acc (bitsOf a) w))
      | none => none
  else none

end Enc

namespace Column
open Enc


end Column


end Rel
