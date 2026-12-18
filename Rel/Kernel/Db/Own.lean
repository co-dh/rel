module

public import Rel.Kernel.Db.ObjectFile
public import Rel.KernelSpec.Encoding
public import Rel.Kernel.Scatter

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Db.Own` the Rel kernels reach; `Rel.Db.Own` imports it. -/

namespace Rel

/-- `Enc.WF` decided on the encoding, never per element: at `foR` its `u1` clause is read off the blocks
    (`Column.u1Ok`, sound by `Verify.u1Ok_bound`), so `none` also where a `u1` block's frame or width admits a value
    of 2, a flagged block of base -1 being read per row. No writer produces one, so `none` is final: no caller falls
    back to a per-element check. -/
def Enc.wf? (t : QAtomicType) (n : USize) (e : Enc) : Option (PLift (Enc.WF t n e)) :=
  match e with
  | .foR md pk =>
    if h : t.width.isSome ∧ (t = .u1 → Column.u1Ok md pk = true) ∧ n.toNat ≤ Column.blk md * Column.nblk md ∧
        Column.lgOk md ∧ (∀ b < Column.nblk md, Column.nulAt md b = true → ∃ j < Column.blk md,
          b * Column.blk md + j < n.toNat ∧ Column.foRNul md pk (Column.blockStarts md) (b * Column.blk md + j) = true) ∧
        Column.stepOk md
    then some ⟨by
      cases t <;> exact ⟨h.1, fun hu i hi v hv =>
        Verify.u1Ok_bound md pk (h.2.1 hu) i (Nat.div_lt_of_lt_mul (by omega)) v hv, h.2.2⟩⟩
    else none
  | .pos => match t with
    | .i64 => some ⟨trivial⟩
    | _ => none

namespace Db

/-- The column of `t` the file `f` holds, or `own::fit`'s refusal: the first three tests word for word (a type with a
    width, its code, kind 2), then `Enc.wf?`, which the extern checks block by block with its own texts, and the writer's layout
    (`Kernel.foROk`: `Coc.foRStd`, `own::fit`'s `Coc::std`); then, where `nul` is `false`, no block flagged (`Kernel.hasNul`, one width
    byte a block), so a column of no null is typed from its block headers and no row is read. -/
def ownCol (t : QAtomicType) (nul : Bool) (f : OwnFile) :
    Except String ((n : USize) × {e : Enc // Enc.WF t n e ∧ (nul = false → Kernel.hasNul e = false) ∧
      Kernel.foROk n e = true}) := do
  if t.width.isNone then throw s!"type code {t.code}: a type of no fixed width, which the own format holds no column of"
  unless f.code == t.code.toUInt8 do throw s!"byte 9: atom type code {t.code}, found {f.code}"
  match f.kind, f.parts with
  | 2, #[md, pk] => match Enc.wf? t f.count (.foR md pk) with
    | some ⟨h⟩ =>
      if hv : Kernel.foROk f.count (.foR md pk) = true then
        if hn : nul = false → Kernel.hasNul (.foR md pk) = false then pure ⟨f.count, .foR md pk, h, hn, hv⟩
        else throw s!"part 0: a block flagged as holding a null, in a column of type code {t.code} read as holding none"
      else throw s!"a Frame of Reference column of {f.count} elements in the writer's layout (`Coc.foRStd`), found \
        {md.size} metadata bytes and a {pk.size}-byte pack"
    | none => throw s!"a Frame of Reference column that is not {f.count} well-formed elements of {repr t} (`Enc.wf?`)"
  | k, _ => throw s!"byte 10: a column of kind 2, found kind {k}"

/-- The column `e` of `count` elements of type code `code` as a kind 2 file of its `foR`'s metadata and pack
    (`ownImage`); positions have no file (PLAN 6.13), so nothing is written. The extern writes a temporary beside
    `path` and renames it over `path`, so a mapping of the old file keeps its pages. Missing parent directories are
    created. -/
@[extern "qlean_own_write"]
def ownWrite (path : @& String) (code : UInt8) (count : USize) (e : @& Enc) : IO Unit :=
  match e with
  | .foR md pk => do
    if let some d := (System.FilePath.mk path).parent then IO.FS.createDirAll d
    IO.FS.writeBinFile path (← IO.ofExcept (ownImage ⟨code, 2, count, #[md, pk]⟩))
  | .pos => pure ()

/-- A side of `1` of `count` rows as its file: kind 5, the count and no part (`ownImage`), written as `ownWrite`
    writes. -/
@[extern "qlean_own_write_one"]
def ownWriteOne (path : @& String) (count : USize) : IO Unit := do
  if let some d := (System.FilePath.mk path).parent then IO.FS.createDirAll d
  IO.FS.writeBinFile path (← IO.ofExcept (ownImage ⟨0, 5, count, #[]⟩))

/-- The column of `t` the file at `path` holds, mapped and not read, with its `Enc.WF` proof, its writers' layout
    (`Kernel.foROk`: `own::fit`'s `Coc::std`, so a reader passes it to every kernel unchecked) and, where `nul` is
    `false`, no block flagged: `ownCol` of `ownParse`. The extern also refuses a part the Rust kernels could read
    outside of (`own::check`: Frame of Reference block widths and offsets), which this body does not model. -/
@[extern "qlean_own_map"]
def ownMap (path : @& String) (t : QAtomicType) (nul : Bool) :
    IO ((n : USize) × {e : Enc // Enc.WF t n e ∧ (nul = false → Kernel.hasNul e = false) ∧
      Kernel.foROk n e = true}) := do
  IO.ofExcept (ownCol t nul (← IO.ofExcept (ownParse (← IO.FS.readBinFile path))))

/-- The side the file `b` holds by its header (`ownParse`), with its count: `none` a side of `1` (kind 5), `some t` a
    column of the atom `t` whose `code` the header's byte 9 is; a code of no atom is refused. -/
def ownHeadOf (b : ByteArray) : Except String (Option QAtomicType × USize) := do
  let f ← ownParse b
  if f.kind == 5 then return (none, f.count)
  -- `ofNat` clamps past the last constructor, so the range of a byte reaches every atom
  let some t := (Array.range 256).map QAtomicType.ofNat |>.find? (·.code.toUInt8 == f.code)
    | throw s!"byte 9: an atom type code, found {f.code}"
  return (some t, f.count)

/-- What the file at `path` holds, read from its header alone (`ownHeadOf`): which side, and its count. No part is
    answered, so the extern unmaps the file and makes no test of the parts (`own::head_at`). -/
@[extern "qlean_own_head"]
def ownHead (path : @& String) : IO (Option QAtomicType × USize) := do
  IO.ofExcept (ownHeadOf (← IO.FS.readBinFile path))

end Db

end Rel
