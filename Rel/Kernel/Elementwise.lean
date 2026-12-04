module

public import Rel.Kernel.Coc
public import Rel.Kernel.Need
public import Rel.Kernel.Op
public import Rel.Kernel.Value

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! The part of `Rel.Kernel.Elementwise` the Rel kernels reach; `Rel.Kernel.Elementwise` imports it. -/


namespace Rel.Kernel.Ew

/-- Storage classes. `bits` is a `widen` source only: a boolean payload is one bit per element, so
no arithmetic loop is instantiated over it. -/
def u8 : UInt8 := 0
def i16 : UInt8 := 1
def i32 : UInt8 := 2
def f32 : UInt8 := 4

/-- Bytes per element. -/
def width (cls : UInt8) : Nat :=
  if cls == u8 then 1 else if cls == i16 then 2
  else if cls == i32 || cls == f32 then 4 else 8

/-- Element `i` of a dense payload, as raw bits. A read past the end answers `0`, the convention
`Column.bitsAt` sets and for its reason: the caller is bounded by the count. -/
def elem (cls : UInt8) (x : ByteArray) (i : Nat) : UInt64 :=
  Column.bitsAt x (i * width cls) (width cls)

/-- Raw bits read as the signed value q stores at that class. `byte` and `char` are q's only
unsigned fixed-width types and zero-extend; everything else sign-extends, which is what puts q's
null — the minimum of the type — below every other element under a plain comparison. -/
def signed (cls : UInt8) (v : UInt64) : Int64 :=
  if cls == u8 then v.toUInt8.toUInt64.toInt64
  else if cls == i16 then v.toUInt16.toInt16.toInt64
  else if cls == i32 then v.toUInt32.toInt32.toInt64
  else v.toInt64

/-- The integral value verbs. Nothing wraps here: the caller writes the result back at the class's
own width and *that* truncation is q's wrap, so `2147483647i+1i` is `0Ni` without this saying so.

`&` and `|` need no null case — q's null is the least value of the type, so a signed minimum already
answers `0N&1` with `0N`, measured. `^` reads only its right operand's null: `0N^1` is `1` and
`1^0N` is `1`. -/
def intStep (op : UInt8) (nul x y : Int64) : Int64 :=
  if op == add then (if x == nul || y == nul then nul else x + y)
  else if op == sub then (if x == nul || y == nul then nul else x - y)
  else if op == mul then (if x == nul || y == nul then nul else x * y)
  else if op == fill then (if y == nul then x else y)
  else if op == lesser then (if x < y then x else y)
  else if op == greater then (if y < x then x else y)
  -- q divides toward *minus infinity* and takes the matching remainder: measured, `-7 div 2` is
  -- `-4` and `-7 mod 3` is `2`, which is `Int.fdiv` and `Int.fmod`. A zero divisor is `0N` at both
  -- and is tested here, ahead of the machine divide, which traps on it rather than answering.
  else if op == idiv || op == imod then
    (if x == nul || y == nul || y == 0 then nul
     else Int64.ofInt (if op == idiv then Int.fdiv x.toInt y.toInt else Int.fmod x.toInt y.toInt))
  else Kernel.stop (fun _ => s!"intStep: verb {op} has no integral case; `%` answers a float at every operand type") (fun _ => default)

/-- `Int.fdiv`, `Int.fmod` of two words in words: the machine's truncating `/`, `%`, moved one step toward minus
infinity when the division is inexact and the signs differ (`Int.fdiv_eq_tdiv`, `Int.fmod_eq_tmod`). -/
private theorem fdiv_word (x y : Int64) (hy : y ≠ 0) :
    Int64.ofInt (x.toInt.fdiv y.toInt) = (if x % y != 0 && (x < 0) != (y < 0) then x / y - 1 else x / y) ∧
    Int64.ofInt (x.toInt.fmod y.toInt) = (if x % y != 0 && (x < 0) != (y < 0) then x % y + y else x % y) := by
  have hq : Int64.ofInt (x.toInt.tdiv y.toInt) = x / y :=
    (Int64.ofInt_eq_iff_bmod_eq_toInt _ _).2 (Int64.toInt_div x y).symm
  have hr : Int64.ofInt (x.toInt.tmod y.toInt) = x % y := by rw [← Int64.toInt_mod, Int64.ofInt_toInt]
  have hd : y.toInt ∣ x.toInt ↔ x % y = 0 := by
    rw [Int.dvd_iff_tmod_eq_zero, ← Int64.toInt_mod, ← Int64.toInt_zero, Int64.toInt_inj]
  have hx : 0 ≤ x.toInt ↔ ¬ x < 0 := by rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]; omega
  have hy' : 0 ≤ y.toInt ↔ ¬ y < 0 := by rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]; omega
  have hy0 : y.toInt ≠ 0 := fun h => hy (Int64.toInt_inj.1 (h.trans Int64.toInt_zero.symm))
  rw [Int.fdiv_eq_tdiv, Int.fmod_eq_tmod, Int64.ofInt_sub, Int64.ofInt_add, hq, hr]
  by_cases h0 : x % y = 0
  · simp [hd, h0]
  · have hn : ¬ y.toInt ∣ x.toInt := fun h => h0 (hd.1 h)
    have hs : (y < 0 → y.toInt < 0) ∧ (¬ y < 0 → 0 < y.toInt) :=
      ⟨fun h => by rwa [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at h, fun h => by have := hy'.2 h; omega⟩
    by_cases ha : x < 0 <;> by_cases hb : y < 0 <;> simp [hn, hx, hy', h0, ha, hb]
    · have := hs.1 hb; simp [Int.sign_eq_neg_one_of_neg this, Int64.toNatClampNeg, Int.toNat_of_nonpos (Int.le_of_lt this)]
    · have := hs.2 hb; simp [Int.sign_eq_one_of_pos this, Int.natAbs_of_nonneg (Int.le_of_lt this)]

/-- What `intStep` runs as: `idiv` and `imod` by `fdiv_word`, where `Int.fdiv`, `Int.fmod` of `toInt` run in GMP once an
operand is past a small `Int`; every other verb is `intStep` itself. -/
def intStepImpl (op : UInt8) (nul x y : Int64) : Int64 :=
  if (op == idiv || op == imod) && !(x == nul || y == nul || y == 0) then
    let c := x % y != 0 && (x < 0) != (y < 0)
    if op == idiv then (if c then x / y - 1 else x / y) else (if c then x % y + y else x % y)
  else intStep op nul x y

@[csimp] theorem intStep_eq_intStepImpl : @intStep = @intStepImpl := by
  funext op nul x y; unfold intStepImpl; split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at h
    obtain ⟨ho, hn⟩ := h
    have hw := fdiv_word x y hn.2
    rcases ho with rfl | rfl
    · show (if x == nul || y == nul || y == 0 then nul else Int64.ofInt (Int.fdiv x.toInt y.toInt)) = _
      simp [hn, hw.1]
    · show (if x == nul || y == nul || y == 0 then nul else Int64.ofInt (Int.fmod x.toInt y.toInt)) = _
      simp [hn, hw.2, show (imod == idiv) = false by decide]
  · rfl

end Rel.Kernel.Ew
