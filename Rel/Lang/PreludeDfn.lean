module

public import Rel.Core.Along
public import Rel.Lang.DfnLaw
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
public import Rel.Lang.PreludeRows
public import Rel.Core.Fix
public import Rel.Core.Step

@[expose] public section

/-! The definitions of `flat`, `foldI`, `dom`, `ran`, `nil`, `front` (`Programs/Prelude.lean`) mean their rows (B10c2):
    `Tm.<sym>Def_row` proves each term equal to the row at every object (these rows have no `num` variable, so need
    no universe). `length` and `sum` (C3) carry the universes of their base and step, so their theorems take the
    universe hypotheses themselves.
    Q3 = H (B10d): `Tm.<sym>Def_den` is about the body the prelude elaborates, `prelude.<sym>.body` (`Expand.emit`),
    at any objects (`Tm.instObj`); the Lean-built term's theorem, renamed `Tm.<sym>Def_row`, is its middle step. -/

namespace Rel.Lang

open Rel.Core.Rel hiding inl inr junc

/-- `pull(f, Q) ≜ dom(f Q)`, the row `pullRow` given `f`, `Q`: a program's `pull(…)` elaborates to the row. -/
def Tm.pullDef {A B : Obj} (f : Tm A B) (Q : Tm B B) : Tm A A := .arg (.arg (.prim pullRow) f) Q

/-- `any(f, P) ≜ ran(P f)`. -/
def Tm.anyDef {A B : Obj} (f : Tm A B) (P : Tm A A) : Tm B B := .ran (.comp P f)

/-- `all(f, P) ≜ ran(f) − ran((dom(f) − P) f)`. -/
def Tm.allDef {A B : Obj} (f : Tm A B) (P : Tm A A) : Tm B B :=
  .diff (.ran f) (.ran (.comp (.diff (.dom f) P) f))

/-- `length ≜ ⦇[0, π₁ succ]⦈`, the base `0` on the universe `u₀`, the step on `u`. -/
def Tm.lengthDef {E : Obj} (u₀ u : Tm .long .long) : Tm (.arr E) .long :=
  .fold (.ran (.comp u₀ (.uni (A := .atom .i64) (zeroCol .i64)))) (.comp .outl (Tm.cut1 succRow u))

/-- At the universes `u₀`, `u` the coreflexive on `P` (every number, or an initial segment), `length` means the row
    cut to `u`; at every number, the row. -/
theorem Tm.lengthDef_row (ρ : Val) {E : Obj} (u₀ u : Tm .long .long) {P : Obj.long.El → Prop}
    (hP : (∀ x, P x) ∨ Seg .long P) (hU₀ : ∀ x y, u₀.den ρ x y ↔ x = y ∧ P x) (hU : ∀ x y, u.den ρ x y ↔ x = y ∧ P x)
    (x : (Obj.arr E).El) (hx : Short _ x) (w : Obj.long.El) :
    ((Tm.lengthDef u₀ u).den ρ x w ↔ (Tm.comp (.prim lengthRow) u).den ρ x w) ∧
      ((∀ x, P x) → ((Tm.lengthDef u₀ u).den ρ x w ↔ (Tm.prim lengthRow : Tm (.arr E) .long).den ρ x w)) := by
  -- `⦇[0, π₁ succ]⦈`: the counts `0…n` rise from `0`, so all are in `P` iff `n` is
  have hd := count_iff (ranZeroCol_den (t := .i64) (by decide) u₀ ρ hU₀) hU x hx w
  simp only [Tm.lengthDef, Tm.den, Prim.den_lengthRow, Tm.cut1_succ_den ρ u fun x y h => ((hU x y).1 h).1]
  rw [hd]
  have hx : x.length < 2 ^ 63 := hx
  have hc : (∀ t ≤ x.length, P (Int64.ofNat t)) ↔ P (Int64.ofNat x.length) :=
    chain_in hP Int64.ofNat x.length fun _ => ⟨by decide, fun t ht => by
      rw [Int64.toInt_ofNat_of_lt (by omega), Int64.toInt_ofNat_of_lt (by omega)]; omega⟩
  refine ⟨⟨fun ⟨hp, hw⟩ => Exists.intro _ ⟨⟨rfl, hx⟩, (hU _ _).2 ⟨hw.symm, hc.1 hp⟩⟩, ?_⟩,
    fun hall => ⟨fun h => ⟨h.2, hx⟩, fun h => ⟨fun _ _ => hall _, h.1⟩⟩⟩
  rintro ⟨b, ⟨rfl, -⟩, hbw⟩
  obtain ⟨hw, hp⟩ := (hU _ _).1 hbw
  exact ⟨hc.2 hp, hw.symm⟩

/-- At the universes `u₀`, `u` of `length` (`P` every number, or an initial segment), `asc(P)`'s definition, with the
    count `Tm.lengthDef u₀ u`, means the row cut to `P` where `dom P` has a short list ascending by `Obj.lt`; at every
    number, the row (`ascDen`, `Prim.den_ascRow`); `G` is `>` on `dom Pa` (`hG`). -/
theorem Tm.ascDef_row (ρ : Val) {B : Obj} (Pa G : Tm B B) (u₀ u : Tm .long .long) {P : Obj.long.El → Prop}
    (hG : ∀ x y, (∃ c, Pa.den ρ x c) → (∃ c, Pa.den ρ y c) → (G.den ρ x y ↔ B.lt y x))
    (hP : (∀ x, P x) ∨ Seg .long P) (hU₀ : ∀ x y, u₀.den ρ x y ↔ x = y ∧ P x) (hU : ∀ x y, u.den ρ x y ↔ x = y ∧ P x)
    (hp : ∃ ys : List B.El, ys.Pairwise B.lt ∧ (∀ b, b ∈ ys ↔ ∃ c, Pa.den ρ b c) ∧ ys.length < 2 ^ 63) (j : Int64)
    (a : B.El) :
    ((Tm.ascDef Pa G (Tm.lengthDef u₀ u)).den ρ j a ↔ P j ∧ ascDen B (fun b => ∃ c, Pa.den ρ b c) j a) ∧
      ((∀ x, P x) → ((Tm.ascDef Pa G (Tm.lengthDef u₀ u)).den ρ j a ↔ ascDen B (fun b => ∃ c, Pa.den ρ b c) j a)) := by
  have h := Tm.ascDef_of_len ρ Pa G (Tm.lengthDef u₀ u) P hG (fun zs hs w => by
    rw [(Tm.lengthDef_row ρ u₀ u hP hU₀ hU zs hs w).1]
    simp only [Tm.den, Prim.den_lengthRow, Relation.Comp, hU]
    constructor
    · rintro ⟨b, ⟨rfl, -⟩, rfl, hb⟩; exact ⟨rfl, hb⟩
    · rintro ⟨rfl, hb⟩; exact ⟨_, ⟨rfl, hs⟩, rfl, hb⟩) hp j a
  exact ⟨h, fun hall => by rw [h]; exact ⟨fun h => h.2, fun h => ⟨hall j, h⟩⟩⟩

/-- `pull(f, Q) ≜ dom(f Q)` is `f*(Q)` for a coreflexive `Q`: `f Q Q° f° = f Q f°` as `Q Q° = Q`. -/
theorem Tm.pullDef_den (ρ : Val) {A B : Obj} (f : Tm A B) (Q : Tm B B) (hQ : ∀ x y, Q.den ρ x y → x = y) :
    (Tm.pullDef f Q).den ρ = Core.Rel.pull (f.den ρ) (Q.den ρ) := by
  have e : (Tm.pullDef f Q).den ρ = (Tm.dom (.comp f Q)).den ρ := by
    simp only [Tm.pullDef, Tm.den, Tm.argDen]; exact (Prim.den_pullRow _ _).trans (Tm.dom_den ρ (.comp f Q)).symm
  rw [e]; funext a a'; apply propext
  simp only [Tm.dom_den, Tm.den, Core.Rel.pull, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, Function.flip_def]
  constructor
  · rintro ⟨h1, b, ⟨c, hf, hQc⟩, c', hf', hQc'⟩
    subst h1; obtain rfl := hQ _ _ hQc
    exact ⟨rfl, _, hf, _, hQc, hf⟩
  · rintro ⟨h1, b, hf, c, hQc, hf'⟩
    obtain rfl := hQ _ _ hQc
    exact ⟨h1, _, ⟨_, hf, hQc⟩, _, hf', hQc⟩

/-- `any(f, P) ≜ ran(P f)` is `∃_f(P)` for a coreflexive `P`: `f° P° P f = f° P f` as `P° P = P`. -/
theorem Tm.anyDef_den (ρ : Val) {A B : Obj} (f : Tm A B) (P : Tm A A) (hP : ∀ x y, P.den ρ x y → x = y) :
    (Tm.anyDef f P).den ρ = Core.Rel.any (f.den ρ) (P.den ρ) := by
  funext b b'; apply propext
  simp only [Tm.anyDef, Tm.ran_den, Tm.den, Core.Rel.any, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip, Function.flip_def]
  constructor
  · rintro ⟨h1, x, ⟨c, hP1, hf⟩, c', hP2, hf'⟩
    obtain rfl := hP _ _ hP1
    exact ⟨h1, _, hf, _, hP1, h1 ▸ hf⟩
  · rintro ⟨h1, x, hf, c, hP1, hf'⟩
    obtain rfl := hP _ _ hP1
    exact ⟨h1, _, ⟨_, hP1, hf⟩, _, hP1, hf'⟩

end Rel.Lang
