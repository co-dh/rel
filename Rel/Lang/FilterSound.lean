module

public import Rel.RepDistinct
public import Rel.RepCols
public import Rel.RepSetOps
public import Rel.Run.Lang.TmGen
public import Rel.Lang.GenKSpec
public import Rel.RepCanon
public import Rel.Lang.CataOfDen
public import Rel.Lang.DfnLaw
public import Rel.Lang.RowDen
public import Rel.ObjOrder

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `filterBy(p, x)` fused (`Tm.filterGen`) means its definition `dom(x) asc(pull(x, p)) x`: `p` run row-aligned keeps
a row exactly where `p` relates its value (`Tm.filt?_spec`), and with the keys the positions (`Tab.keysArePos_pos`)
the kept rows numbered `0 … k-1` are that definition (`Tab.filterPos_spec`). -/

namespace Rel.Lang

open Rel Rel.Rep Rel.Kernel
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- A selection (`Tm.sel?`) keeps every row owned and reads row `i` as its meaning reads row `i`. -/
theorem Tm.sel?_spec {A B : Obj} (t : Tm A B) {f : (n : USize) → Vals A n → Vals B n} (h : t.sel? = some f)
    {n : USize} (x : Vals A n) :
    (Vals.WF x → Vals.WF (f n x)) ∧ ∀ (ρ : Val) i b, t.den ρ (x.row i) b ↔ (f n x).row i = b := by
  induction t generalizing n with
  | id => obtain rfl := Option.some.inj h; exact ⟨fun hx => hx, fun _ _ _ => Iff.rfl⟩
  | pi R k hA hB =>
    obtain rfl := Option.some.inj h; subst hA
    refine ⟨fun hx => ?_, fun ρ i b => ?_⟩
    · have e := Schema.proj_nat (V := fun X => {y : Vals X n // Vals.WF y}) (W := (Vals · n))
        (fV := fun y => ⟨y.1.1, y.2.1⟩) (sV := fun y => ⟨y.1.2, y.2.2⟩) (fW := (·.1)) (sW := (·.2)) (fun y => y.1)
        (fun _ => rfl) (fun _ => rfl) R k hB ⟨x, hx⟩
      simp only [Schema.projVals, cast_eq]; rw [← e]; exact Subtype.property _
    · have e := Schema.proj_nat (V := (Vals · n)) (W := Obj.El) (fV := (·.1)) (sV := (·.2)) (fW := Prod.fst)
        (sW := Prod.snd) (fun y => y.row i) (fun _ => rfl) (fun _ => rfl) R k hB x
      simp only [Tm.den, Schema.projVals, cast_eq]; rw [e]; exact eq_comm
  | outl => obtain rfl := Option.some.inj h; exact ⟨fun hx => hx.1, fun _ _ _ => eq_comm⟩
  | outr => obtain rfl := Option.some.inj h; exact ⟨fun hx => hx.2, fun _ _ _ => eq_comm⟩
  | comp R S ihR ihS =>
    obtain ⟨f₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, h₂, e⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj e
    have eR := ihR h₁ x; have eS := ihS h₂ (f₁ n x)
    refine ⟨fun hx => eS.1 (eR.1 hx), fun ρ i c => ⟨fun ⟨b, hb, hc⟩ => ?_, fun e => ⟨_, (eR.2 ρ i _).2 rfl, (eS.2 ρ i c).2 e⟩⟩⟩
    obtain rfl := (eR.2 ρ i b).1 hb; exact (eS.2 ρ i c).1 hc
  | pair R S ihR ihS =>
    obtain ⟨f₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, h₂, e⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj e
    have eR := ihR h₁ x; have eS := ihS h₂ x
    refine ⟨fun hx => ⟨eR.1 hx, eS.1 hx⟩, fun ρ i ⟨b, c⟩ => ?_⟩
    refine (and_congr (eR.2 ρ i b) (eS.2 ρ i c)).trans ?_
    show _ ↔ ((f₁ n x).row i, (g n x).row i) = (b, c)
    rw [Prod.mk.injEq]
  | _ => cases h


/-- Two rows with one symbol and one reading of their objects mean one relation (`Prim.den` reads only these). -/
theorem Prim.den_of_sym {r r' : Prim} {A B : Obj} {ss : List Sem} (hs : r.sym = r'.sym)
    (ho : r.objs A B (ss.map fun s => (s.1, s.2.1)) = r'.objs A B (ss.map fun s => (s.1, s.2.1))) :
    Prim.den r A B ss = Prim.den r' A B ss := by
  unfold Prim.den; rw [hs, ho]

/-- `dom(T) = 𝟙 ∩ T T°` read pointwise: `a` to itself where `T` relates it. -/
theorem dom_apply {X Y : Type} (T : _root_.Rel X Y) (a b : X) : (𝟙 _ ⊓ T ≫ T°) a b ↔ a = b ∧ ∃ c, T a c :=
  ⟨fun ⟨e, c, h, _⟩ => ⟨e, c, h⟩, fun ⟨e, c, h⟩ => ⟨e, c, h, e ▸ h⟩⟩

/-- **`maskAnd` keeps a row exactly where both masks do**, every word `0`/`1` (`colMap .and`, `colMap_raw`). -/
theorem maskAnd_spec {n : USize} {a b o : Option Enc}
    (ha : ∀ m, a = some m → ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 < 2)
    (hb : ∀ m, b = some m → ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 < 2) (h : maskAnd n a b = .ok o) :
    (∀ m, o = some m → ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 < 2) ∧ ∀ i < n.toNat,
      ((o.elim True fun m => (Enc.raw .i64 n m)[i]?.getD 0 ≠ 0) ↔
        (a.elim True fun m => (Enc.raw .i64 n m)[i]?.getD 0 ≠ 0) ∧ b.elim True fun m => (Enc.raw .i64 n m)[i]?.getD 0 ≠ 0) := by
  cases a with
  | none => cases h; exact ⟨hb, fun _ _ => by simp⟩
  | some a => cases b with
    | none => cases h; exact ⟨ha, fun _ _ => by simp⟩
    | some b =>
      cases he : colMap .and n a b with
      | error => simp [maskAnd, he, Functor.map, Except.map] at h
      | ok e =>
        simp only [maskAnd, he, Functor.map, Except.map, Except.ok.injEq] at h; subst h
        obtain ⟨-, -, -, hr⟩ := colMap_raw he
        have key : ∀ x y : UInt64, x < 2 → y < 2 → x &&& y < 2 ∧ (x &&& y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0) := by
          intro x y; bv_decide
        have hw : ∀ i < n.toNat, (Enc.raw .i64 n e)[i]?.getD 0 =
            (Enc.raw .i64 n a)[i]?.getD 0 &&& (Enc.raw .i64 n b)[i]?.getD 0 := fun i hi => by
          have := hr i hi; simp only [Op.eval, Except.ok.injEq] at this; exact this.symm
        refine ⟨fun m hm i hi => ?_, fun i hi => ?_⟩
        · cases hm; rw [hw i hi]; exact (key _ _ (ha _ rfl i hi) (hb _ rfl i hi)).1
        · simp only [Option.elim]; rw [hw i hi]; exact (key _ _ (ha _ rfl i hi) (hb _ rfl i hi)).2

/-- **`Tm.filt?` runs `t` row-aligned**: its mask words are `0`/`1`, and `t` relates row `i` to `b` exactly where
the mask keeps row `i` (`none` keeps every row) and `b` is the answer's row `i`. -/
theorem Tm.filt?_spec {A B : Obj} (t : Tm A B) :
    ∀ {f : (n : USize) → Vals A n → Except String (Vals B n × Option Enc)}, t.filt? = some f →
    ∀ {n : USize} (x : Vals A n) {y : Vals B n} {mo : Option Enc}, f n x = .ok (y, mo) →
      (∀ m, mo = some m → ∀ i < n.toNat, (Enc.raw .i64 n m)[i]?.getD 0 < 2) ∧
      ∀ (ρ : Val) (i : Fin n.toNat) b, t.den ρ (x.row i) b ↔
        (mo.elim True fun m => (Enc.raw .i64 n m)[i.1]?.getD 0 ≠ 0) ∧ y.row i = b := by
  induction A, B, t using Tm.filt?.induct
  all_goals sorry
