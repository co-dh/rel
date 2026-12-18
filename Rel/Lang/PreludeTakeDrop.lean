module

public import Rel.Lang.PreludeRows
public import Rel.Lang.PreludeDfn
public import Rel.Lang.PreludeConcat
public import Rel.Lang.PreludeLoop
public import Rel.Run.Lang.Embed
public import Rel.Run.Lang.Expand
public import Rel.Lang.GenSound
public import Rel.Lang.ConvSpec
public import Rel.Lang.RowDen
public import Rel.Lang.Laws.Power
public import Rel.Lang.Laws.Absorb
public import Rel.Lang.Den
public import Rel.Core.Allegory
public import Rel.Lang.Laws.Ecomp
public import Rel.Lang.Laws.EstMap
public import Rel.Lang.Laws.FoldUP
public import Rel.Lang.Laws.PermConv
public import Rel.Core.Fix
public import Rel.Core.Step
public import Rel.Lang.PreludePositions
-- `Array.range`, read when an autoParam of `Gen.relVLit_den` unfolds `wordsFoR`
import all Init.Data.Array.Basic

@[expose] public section

/-! `sized(n) ≜ dom(length n°)`, `split(n) ≜ cat° (sized(n)×𝟙)`, `rsplit(n) ≜ cat° (𝟙×sized(n))` and the four
    projections `take = split π₁`, `drop = split π₂`, `rtake = rsplit π₂`, `rdrop = rsplit π₁` (`Programs/Prelude`):
    q's `n#x`, `n_x`, `(-n)#x`, `(-n)_x` for `0 ≤ n`; no image when `n` exceeds the length. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc
open Classical

/-- A row elaborated at its number atoms (`num`, set when a call is specialised) means what the row means: `Prim.den`
    reads only `sym` and `sig`. -/
theorem Prim.den_num (r : Prim) (ns : List (String × List QAtomicType)) :
    Prim.den {r with num := ns} = Prim.den r := rfl

/-- **An `i64` literal `{(∗, w)}`** of a body, its column the payload `m`, `p` that `Expand.atomE` writes for
    the word `ws` that `Expand.atomE` writes for `w`: its one value is `w`. `he` reads the word from the text
    (`Gen.atom_get`), never through the encoder. -/
theorem Gen.relVLit_den (ρ : Val) (w : Int64) {ws : List Nat}
    (he : Gen.fits 64 ws = true ∧ (Gen.word ws 0).toInt64 = w := by decide +kernel)
    (a : Obj.one.El) (b : Int64) :
    (Tm.val (Gen.relV Obj.one (.atom .i64) (USize.ofNat 1) (Gen.oneV false (USize.ofNat 1))
      (Gen.atom .i64 (USize.ofNat 1) ws)).fst).den ρ a b ↔ b = w := by
  have hr : ∀ i, ValsB.row (o := false) (A := .atom .i64) (Gen.atom .i64 (USize.ofNat 1) ws).1 i = w := by
    intro i
    have hi : i.1 = 0 := by have := i.2; simp [USize.toNat_ofNat] at this; omega
    rw [Vals.row_atom, (Gen.atom_get (t := .i64)
      ⟨by rw [show (USize.ofNat 1).toNat = 1 by simp [USize.toNat_ofNat]]; exact he.1, nofun⟩ (by decide) i).1]
    simp only [hi]; exact he.2
  exact (Tm.relV_den (A := .one) (B := .atom .i64) (n := USize.ofNat 1) ρ (Gen.oneV false (USize.ofNat 1)) _ a b).trans
    ⟨fun ⟨i, _, h⟩ => by rw [← h, hr], fun h => ⟨⟨0, by simp [USize.toNat_ofNat]⟩, Subsingleton.elim _ _, by rw [hr, h]⟩⟩

/-- The `i64` literal `{(∗, w)}` of a body, `ws` the word `Expand.atomE` writes for `w` (`Gen.relVLit_den`). -/
def Tm.litI64 (ws : List Nat) : Tm .one .long :=
  .val (Gen.relV .one (.atom .i64) (USize.ofNat 1) (Gen.oneV false (USize.ofNat 1)) (Gen.atom .i64 (USize.ofNat 1) ws)).fst

/-- `sized(n)` as a body elaborates it, `N` the count: `dom(length n°)`, `length` at `i64`. -/
def Tm.sized {B : Obj} (N : Tm .one .long) : Tm (.arr B) (.arr B) :=
  .arg (.prim domRow) (.comp (.prim {lengthRow with num := [("ℕ", [.i64])]} : Tm (.arr B) .long) N.conv)

/-- `sized(n)` keeps the lists of length `n`. -/
theorem Tm.sized_den (ρ : Val) {B : Obj} (N : Tm .one .long) (n : Int64) (hn : ∀ u v, N.den ρ u v ↔ v = n)
    (a b : List B.El) : (Tm.sized N : Tm (.arr B) (.arr B)).den ρ a b ↔ a = b ∧ (a.length : Int) = n.toInt := by
  have hlt := n.toInt_lt
  simp only [Tm.sized, Tm.den, Tm.argDen, Prim.den_domRow, Prim.den_num, Prim.den_lengthRow, Relation.Comp,
    Core.Rel.graph, hn, Pi.inf_apply, inf_Prop_eq, flip, Function.flip_def]
  constructor
  · rintro ⟨rfl, _, ⟨_, ⟨rfl, h⟩, e⟩, -⟩
    refine ⟨rfl, ?_⟩; rw [← e, Int64.toInt_ofNat_of_lt h]
  · rintro ⟨rfl, h⟩
    have hk : a.length < 2 ^ 63 := by omega
    have e : Int64.ofNat a.length = n := by rw [← Int64.toInt_inj, Int64.toInt_ofNat_of_lt hk]; exact h
    exact ⟨rfl, (), ⟨_, ⟨rfl, hk⟩, e⟩, _, ⟨rfl, hk⟩, e⟩

/-- The body of `take`, `drop` (`e = false`: `split`) or `rtake`, `rdrop` (`e = true`: `rsplit`) as it
    elaborates: `cat°`, `sized` on the half `e` names, then `s` picks a half. -/
def Tm.cutBody {B : Obj} (N : Tm .one .long) (e : Bool) (s : Tm (.prod (.arr B) (.arr B)) (.arr B)) : Tm (.arr B) (.arr B) :=
  .comp (.comp (B := .prod (.arr B) (.arr B)) (.prim (rowOf "uncat"))
    (cond e (.pair (.comp .outl .id) (.comp .outr (Tm.sized N))) (.pair (.comp .outl (Tm.sized N)) (.comp .outr .id)))) s

/-- **The cut at `n`** (from the end when `e`), `s` read by `f`: `m = n` elements on the sized side. -/
theorem Tm.cutVar_den (ρ : Val) {B : Obj} (N : Tm .one .long) (e : Bool) (s : Tm (.prod (.arr B) (.arr B)) (.arr B))
    (f : List B.El × List B.El → List B.El) (hs : ∀ p ys, s.den ρ p ys ↔ ys = f p)
    (n : Int64) (hn : ∀ u v, N.den ρ u v ↔ v = n) (xs ys : List B.El) :
    (Tm.cutBody N e s).den ρ xs ys ↔ ∃ m ≤ xs.length, (m : Int) = n.toInt ∧
      ys = f (cond e (xs.take (xs.length - m), xs.drop (xs.length - m)) (xs.take m, xs.drop m)) := by
  cases e <;> simp only [Tm.cutBody, cond, Tm.den, Prim.den_uncat, flip, Function.flip_def, Relation.Comp,
      Core.Rel.rpair, Core.Rel.graph, Prod.exists, Tm.sized_den ρ N n hn, hs] <;> constructor
  · rintro ⟨a, b, ⟨_, _, rfl, ⟨_, rfl, rfl, hl⟩, _, rfl, rfl⟩, rfl⟩
    exact ⟨_, by simp, hl, by simp⟩
  · rintro ⟨m, hm, hl, rfl⟩
    exact ⟨_, _, ⟨_, _, (List.take_append_drop m xs).symm, ⟨_, rfl, rfl, by simp; omega⟩, _, rfl, rfl⟩, rfl⟩
  · rintro ⟨a, b, ⟨_, _, rfl, ⟨_, rfl, rfl⟩, _, rfl, rfl, hl⟩, rfl⟩
    exact ⟨_, by simp, hl, by simp⟩
  · rintro ⟨m, hm, hl, rfl⟩
    exact ⟨_, _, ⟨_, _, (List.take_append_drop _ xs).symm, ⟨_, rfl, rfl⟩, _, rfl, rfl, by simp; omega⟩, rfl⟩

/-- `take`, `drop`, `rtake` or `rdrop` at the literal word `ws` as `rel_program` emits it: the count is used
    once, so the elaborator puts the literal in its place and no call node is left. -/
def Tm.cutLit (B : Obj) (e : Bool) (s : Tm (.prod (.arr B) (.arr B)) (.arr B)) (ws : List Nat) : Tm (.arr B) (.arr B) :=
  Tm.cutBody (Tm.litI64 ws) e s

/-- `Tm.cutVar_den` at the count `1`: `m = 1`. -/
theorem Tm.cutLit_one (ρ : Val) {B : Obj} (e : Bool) (s : Tm (.prod (.arr B) (.arr B)) (.arr B)) (f : List B.El × List B.El → List B.El)
    (hs : ∀ ρ p ys, s.den ρ p ys ↔ ys = f p) (xs ys : List B.El) :
    (Tm.cutLit B e s [1]).den ρ xs ys ↔ 1 ≤ xs.length ∧
      ys = f (cond e (xs.take (xs.length - 1), xs.drop (xs.length - 1)) (xs.take 1, xs.drop 1)) := by
  refine (Tm.cutVar_den _ _ e s f (hs _) 1 (fun u v => Gen.relVLit_den ρ 1 (a := u) (b := v)) xs ys).trans ?_
  rw [show (1 : Int64).toInt = 1 by decide]
  exact ⟨fun ⟨m, hm, h, e⟩ => by obtain rfl : m = 1 := by omega
                                 exact ⟨hm, e⟩, fun ⟨hm, e⟩ => ⟨1, hm, rfl, e⟩⟩

/-- `drop({(∗,1)})` drops the head. -/
theorem Tm.cutLit_dropOne (ρ : Val) {B : Obj} (xs ys : (Obj.arr B).El) :
    (Tm.cutLit B false .outr [1]).den ρ xs ys ↔ ∃ a, xs = a :: ys := by
  rw [Tm.cutLit_one ρ false .outr Prod.snd (fun _ _ _ => by simp [Tm.den, Core.Rel.graph])]
  cases xs <;> simp [eq_comm]

/-- `rdrop({(∗,1)})` drops the last element. -/
theorem Tm.cutLit_rdropOne (ρ : Val) {B : Obj} (xs ys : (Obj.arr B).El) :
    (Tm.cutLit B true .outl [1]).den ρ xs ys ↔ ∃ a, xs = ys ++ [a] := by
  rw [Tm.cutLit_one ρ true .outl Prod.fst (fun _ _ _ => by simp [Tm.den, Core.Rel.graph])]
  rcases List.eq_nil_or_concat xs with rfl | ⟨bs, a, rfl⟩
  · simp
  · simp only [List.concat_eq_append, cond_true]
    constructor
    · rintro ⟨-, rfl⟩; exact ⟨a, by simp⟩
    · rintro ⟨a', h⟩; obtain ⟨rfl, -⟩ := List.append_inj' h rfl; simp

/-- `rtake({(∗,1)})` keeps the last element. -/
theorem Tm.cutLit_rtakeOne (ρ : Val) {B : Obj} (xs ys : (Obj.arr B).El) :
    (Tm.cutLit B true .outr [1]).den ρ xs ys ↔ ∃ bs a, xs = bs ++ [a] ∧ ys = [a] := by
  rw [Tm.cutLit_one ρ true .outr Prod.snd (fun _ _ _ => by simp [Tm.den, Core.Rel.graph])]
  rcases List.eq_nil_or_concat xs with rfl | ⟨bs, a, rfl⟩
  · simp
  · simp only [List.concat_eq_append, cond_true]
    constructor
    · rintro ⟨-, rfl⟩; exact ⟨bs, a, rfl, by simp⟩
    · rintro ⟨bs', a', h, rfl⟩; obtain ⟨-, h2⟩ := List.append_inj' h rfl; simp [h2]

/-- `last ≜ snoc° π₂` as a call elaborates it, `c`, `cv`, `os` the call. -/
def Tm.lastCall (B : Obj) (c : Lean.Name) (cv : Option Lean.Name) (os : List Obj) : Tm (.arr B) B :=
  Tm.call [] c cv os (.comp (B := .prod (.arr B) B) (.prim (rowOf "unsnoc")) .outr)

theorem Tm.lastCall_den (ρ : Val) {B : Obj} {c : Lean.Name} {cv : Option Lean.Name} {os : List Obj}
    (xs : (Obj.arr B).El) (a : B.El) : (Tm.lastCall B c cv os).den ρ xs a ↔ ∃ ys, xs = ys ++ [a] := by
  simp only [Tm.lastCall, Tm.den, Relation.Comp, Prim.den_unsnoc, flip, Function.flip_def, Core.Rel.graph,
    Prod.exists]
  exact ⟨fun ⟨ys, b, h, e⟩ => ⟨ys, e ▸ h⟩, fun ⟨ys, h⟩ => ⟨ys, a, h, rfl⟩⟩

end Rel.Lang
