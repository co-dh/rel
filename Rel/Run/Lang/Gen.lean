module

public import Rel.Run.Lang.Lazy
import all Init.Data.Array.Basic

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! What the code a `rel_program` definition expands into names besides `GenK`: a definition's listed value
    (`Gv`, `entry`), and the literal columns rebuilt from their payloads. -/


namespace Rel.Lang

open Tab

namespace Gen

open Rel Rel.Kernel

/-- A definition's value with its objects: what `rel_program n` lists as `n.expanded`. -/
abbrev Gv := (A : Obj) × (B : Obj) × Except String (Tab A B)

def entry (n : String) (A B : Obj) (c : Except String (Tab A B)) : String × Gv := (n, ⟨A, B, c⟩)
/-! ### Leaves: the values `build` put in the term, rebuilt from their payloads -/

/-- Word `i` of the text `ws`: chunk `i / 64` is the little-endian `Nat` of 64 words, as `Expand.natE` writes it. A
    chunk is one `Nat` literal because the kernel reads it by GMP, where a string literal costs it quadratic time. -/
def word (ws : List Nat) (i : Nat) : UInt64 := UInt64.ofNat (ws.getD (i / 64) 0 >>> (64 * (i % 64)))

/-- The chunks `ws` hold `b` bits: `(b + 4095) / 4096` chunks of 4096 bits, none set at or past bit `b`, so a text with
    bits to spare is refused, never read short. -/
def fits (b : Nat) : List Nat → Bool
  | [] => b == 0
  | w :: ws => b != 0 && decide (w < 2 ^ min 4096 b) && fits (b - 4096) ws

/-- Words `0 … n - 1` of the text `ws` (`words_getElem`). -/
def words (n : Nat) (ws : List Nat) : Array UInt64 :=
  -- `a` bound outside the row function: `List.getD` inside it walks the list once per row
  let a := ws.toArray; (Array.range n).map fun i => UInt64.ofNat (a.getD (i / 64) 0 >>> (64 * (i % 64)))

theorem words_getElem {n : Nat} {ws : List Nat} {i : Nat} (h : i < (words n ws).size) :
    (words n ws)[i] = word ws i := by
  simp only [words, word, Array.getElem_map, Array.getElem_range, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

/-- The words `ws` as bytes, little-endian: the payload `Kernel.wordsFoR` encodes. -/
abbrev bytes (ws : Array UInt64) : ByteArray := ws.foldl (init := .empty) fun acc w => Column.pushBits acc w 8

/-- `Kernel.wordsFoR ws nul` written out, so run calls the extern encoder and the `wordsFoR` lemmas apply as they are. -/
abbrev wordsEnc (ws : Array UInt64) (nul : ByteArray := .empty) (a : QAtomicType := .i64) : Enc :=
  Coc.encode (USize.ofNat32 8 (by decide)) (bytes ws) nul 1 a.unsigned a.forbidden

/-- The column of `t` holding words `0 … n - 1` of the text `ws`, through the kernel encoder, and its fit as its ok
    bit: the text holds exactly `n` words (`fits`), each `0` or `1` at `u1` (`wordsFoR_closed`), else a blank column
    with bit false, never a wrong column read as right. -/
def atom (t : QAtomicType) (n : USize) (ws : List Nat) (hw : t.width.isSome = true := by first | decide | assumption) :
    Arr t n × Bool :=
  if h : fits (64 * n.toNat) ws = true ∧
      (t = .u1 → ∀ i (h : i < (words n.toNat ws).size), (words n.toNat ws)[i] < 2) then
    (Arr.mk (wordsEnc (words n.toNat ws)) ((Verify.wordsFoR_closed (words n.toNat ws) (by simp [words])).2.2 hw h.2)
      (Verify.hasNul_wordsFoR (words n.toNat ws)), true)
  else blank
where blank := (Arr.mk (wordsEnc (Array.replicate n.toNat 0))
  ((Verify.wordsFoR_closed (Array.replicate n.toNat 0) (by simp)).2.2 hw fun _ _ _ => by simp)
  (Verify.hasNul_wordsFoR _), false)

/-- The column of `t` holding the words `lo, lo + 1, …, lo + n - 1`, through the kernel encoder, as `atom` builds one
    from a text: a run of consecutive words written as this one node, where `atom`'s text, one `Nat` per 64 words, is
    compiled to one `let` per chunk and a universe `0…499999` passed `maxRecDepth` (OBJ-DEPTH). Its bit as `atom`'s. -/
def range (t : QAtomicType) (n : USize) (lo : UInt64) (hw : t.width.isSome = true := by first | decide | assumption) :
    Arr t n × Bool :=
  let ws := (Array.range n.toNat).map fun k => lo + k.toUInt64
  if h : t = .u1 → ∀ i (h : i < ws.size), ws[i] < 2 then
    (Arr.mk (wordsEnc ws) ((Verify.wordsFoR_closed ws (by simp [ws])).2.2 hw h) (Verify.hasNul_wordsFoR ws), true)
  else atom.blank t n hw

/-- A nullable column rebuilt as `atom` rebuilds one, row `i` null where bit `i` of the bitmap text `nl` is set
    (`wordsFoR_nul`), `nl` holding exactly `n` bits; a text that does not fit, or holds the forbidden word in a non-null row, is `atom`'s
blank column with bit false. -/
def opt (t : QAtomicType) (n : USize) (ws nl : List Nat) (hw : t.width.isSome = true := by first | decide | assumption) :
    Opt t n × Bool :=
  let nul := bytes (words ((n.toNat + 63) / 64) nl)
  if h : fits (64 * n.toNat) ws = true ∧ fits n.toNat nl = true ∧ (t = .u1 → ∀ i (h : i < (words n.toNat ws).size),
      Column.bitAt nul i = false → (words n.toNat ws)[i] < 2) ∧
      (∀ i (h : i < (words n.toNat ws).size), Column.bitAt nul i = false →
        (words n.toNat ws)[i] ≠ t.forbidden.toUInt64) then
    (Opt.mk (wordsEnc (words n.toNat ws) nul t)
      ((Verify.wordsFoR_nul (a := t) (words n.toNat ws) nul (by simp [words])).2.2.2 hw h.2.2.1)
      (wordsFoR_noMin (words n.toNat ws) nul (by simp [words]) h.2.2.2), true)
  else (Opt.mk (wordsEnc (Array.replicate n.toNat 0) .empty t)
    ((Verify.wordsFoR_closed (a := t) (Array.replicate n.toNat 0) (by simp)).2.2 hw fun _ _ _ => by simp)
    (wordsFoR_noMin (t := t) _ .empty (by simp) fun _ _ _ => by
      rw [Array.getElem_replicate]; intro he
      have hz := t.forbidden_ge; rw [← he] at hz; exact absurd hz (by decide)), false)

/-- A rebuilt column from its rebuilt parts, its bit the `&&` of theirs; at ownership `o`, as `ValsB`. -/
def pairV (o : Bool) (A B : Obj) (n : USize) (x : ValsB o A n × Bool) (y : ValsB o B n × Bool) :
    ValsB o (.prod A B) n × Bool :=
  ((x.1, y.1), x.2 && y.2)
def arrV (o : Bool) (B : Obj) (n m : USize) (lo hi : ColB o .i64 n × Bool) (p : Vals B m × Bool) :
    ValsB o (.arr B) n × Bool :=
  (⟨m, lo.1, hi.1, p.1⟩, lo.2 && hi.2 && p.2)
/-- A set side's columns, an array's (`ValsB`); its cells ascending is `ValsB.cellsOkK`'s, where the literal enters. -/
def setV (o : Bool) (B : Obj) (n m : USize) (lo hi : ColB o .i64 n × Bool) (p : Vals B m × Bool) :
    ValsB o (.set B) n × Bool :=
  (⟨m, lo.1, hi.1, p.1⟩, lo.2 && hi.2 && p.2)
/-- Rebuild a non-empty list column from its bounds and payload. -/
def nonEmptyV (o : Bool) (B : Obj) (n m : USize) (lo hi : ColB o .i64 n × Bool) (p : Vals B m × Bool) :
    ValsB o (.nonEmpty B) n × Bool :=
  (⟨m, lo.1, hi.1, p.1⟩, lo.2 && hi.2 && p.2)
/-- Rebuild an `n`-tuple column from its bounds and payload. -/
def vecV (o : Bool) (k : Nat) (B : Obj) (n m : USize) (lo hi : ColB o .i64 n × Bool) (p : Vals B m × Bool) :
    ValsB o (.vec k B) n × Bool :=
  (⟨m, lo.1, hi.1, p.1⟩, lo.2 && hi.2 && p.2)
/-- Rebuild a bag column from its bounds and payload, an array's columns read up to order. -/
def bagV (o : Bool) (B : Obj) (n m : USize) (lo hi : ColB o .i64 n × Bool) (p : Vals B m × Bool) :
    ValsB o (.bag B) n × Bool :=
  (⟨m, lo.1, hi.1, p.1⟩, lo.2 && hi.2 && p.2)
def sumV (o : Bool) (A B : Obj) (h : Obj.band A B = none) (n : USize) (tag : Arr .u1 n × Bool)
    (x : ValsB true A n × Bool) (y : ValsB true B n × Bool) : ValsB o (.sum A B) n × Bool :=
  (ValsB.ofGen h tag.1 x.1 y.1, tag.2 && x.2 && y.2)
/-- A band sum's one nullable column (`Obj.band`), rebuilt by `opt`. -/
def optV (o : Bool) (A B : Obj) (t : QAtomicType) (h : Obj.band A B = some t) (n : USize) (ws nl : List Nat)
    (hw : t.width.isSome = true := by first | decide | assumption) :
    ValsB o (.sum A B) n × Bool :=
  ((ValsB.ofOpt h (opt t n ws nl hw).1, (opt t n ws nl hw).2))
/-- A side of `1`: no column, so nothing to rebuild and nothing to misfit. -/
def oneV (o : Bool) (n : USize) : ValsB o .one n × Bool := ((), true)
def relV (A B : Obj) (n : USize) (k : Vals A n × Bool) (v : Vals B n × Bool) : Tab A B × Bool :=
  (⟨n, k.1, v.1⟩, k.2 && v.2)
end Gen

end Rel.Lang
