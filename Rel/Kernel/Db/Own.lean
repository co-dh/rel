module

public import Rel.Kernel.Db.ObjectFile
public import Rel.KernelSpec.Encoding

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Db.Own` the Rel kernels reach; `Rel.Db.Own` imports it. -/

namespace Rel

/-- `Enc.WF` decided on the encoding, never per element: at `foR` its `u1` clause is read off the blocks
    (`Column.u1Ok`, sound by `Verify.u1Ok_bound`), so `none` also where a `u1` block's frame or width admits a value
    of 2. No writer produces one (each takes its block's least key from the atom, `QAtomicType.least`), so `none` is
    final: no caller falls back to a per-element check. -/
def Enc.wf? (t : QAtomicType) (n : USize) (e : Enc) : Option (PLift (Enc.WF t n e)) :=
  match e with
  | .foR md pk =>
    if h : t.width.isSome ∧ (t = .u1 → Column.u1Ok md pk = true) ∧ n.toNat ≤ Column.blk md * Column.nblk md ∧
        Column.lgOk md ∧ ∀ b < Column.nblk md, Column.nulAt md b = true → ∃ j < Column.blk md,
          b * Column.blk md + j < n.toNat ∧ Column.foRNul md pk (Column.blockStarts md) (b * Column.blk md + j) = true
    then some ⟨by
      cases t <;> exact ⟨h.1, fun hu i hi v hv =>
        Verify.u1Ok_bound md pk (h.2.1 hu) i (Nat.div_lt_of_lt_mul (by omega)) v hv, h.2.2⟩⟩
    else none
  | .pos => match t with
    | .i64 => some ⟨trivial⟩
    | _ => none

namespace Db

/-- The column of `t` the file `f` holds, or `own::fit`'s refusal: the first three tests word for word (a type with a
    width, its code, kind 2), then `Enc.wf?`, which the extern checks block by block with its own texts and to which it
    adds the writer's layout (`Coc.foRStd`). -/
def ownCol (t : QAtomicType) (f : OwnFile) : Except String ((n : USize) × {e : Enc // Enc.WF t n e}) := do
  if t.width.isNone then throw s!"type code {t.code}: a type of no fixed width, which the own format holds no column of"
  unless f.code == t.code.toUInt8 do throw s!"byte 9: atom type code {t.code}, found {f.code}"
  match f.kind, f.parts with
  | 2, #[md, pk] => match Enc.wf? t f.count (.foR md pk) with
    | some ⟨h⟩ => pure ⟨f.count, .foR md pk, h⟩
    | none => throw s!"a Frame of Reference column that is not {f.count} well-formed elements of {repr t} (`Enc.wf?`)"
  | k, _ => throw s!"byte 10: a column of kind 2, found kind {k}"

/-- The column `e` of `count` elements of type code `code` as a kind 2 file of its `foR`'s metadata and pack
    (`ownWriteFile`); positions have no file (PLAN 6.13), so nothing is written. -/
@[extern "qlean_own_write"]
def ownWrite (path : @& String) (code : UInt8) (count : USize) (e : @& Enc) : IO Unit :=
  match e with
  | .foR md pk => ownWriteFile path code 2 count #[md, pk]
  | .pos => pure ()

/-- The column of `t` the file at `path` holds, mapped and not read (`ownMapFile`), with its `Enc.WF` proof: `ownCol`.
    The extern also refuses a column not in the writer's layout (`own::fit`), which this body does not model. -/
@[extern "qlean_own_map"]
def ownMap (path : @& String) (t : QAtomicType) : IO ((n : USize) × {e : Enc // Enc.WF t n e}) := do
  IO.ofExcept (ownCol t (← IO.ofExcept (ownParse (← IO.FS.readBinFile path))))

end Db

end Rel
