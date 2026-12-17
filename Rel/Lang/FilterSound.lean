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
  case case1 R S ihR ihS =>
    intro f h n x y mo hf
    rw [Tm.filt?] at h
    obtain ⟨f₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, h₂, e⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj e
    obtain ⟨⟨y₁, m₁⟩, hf₁, hf⟩ := GenK.bind_ok hf
    obtain ⟨⟨z, m₂⟩, hg, hf⟩ := GenK.bind_ok hf
    obtain ⟨mo', hma, hf⟩ := GenK.bind_ok hf
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨hR0, hR⟩ := ihR h₁ x hf₁
    obtain ⟨hS0, hS⟩ := ihS h₂ y₁ hg
    obtain ⟨h0, hm⟩ := maskAnd_spec hR0 hS0 hma
    refine ⟨h0, fun ρ i c => ?_⟩
    rw [hm i i.2]
    constructor
    · rintro ⟨b, hb, hc⟩
      obtain ⟨b1, rfl⟩ := (hR ρ i b).1 hb
      obtain ⟨b2, rfl⟩ := (hS ρ i c).1 hc
      exact ⟨⟨b1, b2⟩, rfl⟩
    · rintro ⟨⟨b1, b2⟩, rfl⟩
      exact ⟨_, (hR ρ i _).2 ⟨b1, rfl⟩, (hS ρ i _).2 ⟨b2, rfl⟩⟩
  case case2 r S ihS =>
    intro f h n x y mo hf
    rw [Tm.filt?] at h
    unfold Tm.domFilt at h
    split at h
    swap; · cases h
    rename_i hc
    obtain ⟨hB, hC, hs, ho⟩ := hc
    subst hB hC
    have hden : ∀ ρ a b, ((Tm.prim r).arg S).den ρ a b ↔ a = b ∧ ∃ c, S.den ρ a c := fun ρ a b => by
      simp only [Tm.den, Tm.argDen]; rw [Prim.den_of_sym hs ho, Prim.den_domRow]; exact dom_apply _ a b
    dsimp only at h
    split at h
    · rename_i hA; subst hA; dsimp only at h; split at h
      · rename_i lt R w _
        obtain rfl := Option.some.inj h
        obtain ⟨c, hc, hf⟩ := GenK.bind_ok hf
        obtain ⟨m, hm, hf⟩ := GenK.bind_ok hf
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨-, hmw⟩ := colMap_post hm
        cases w
        rename_i a T b u r' hS hT hu hr ha hb hn hcl
        have hTd : ∀ ρ (p q : Int64), T.den ρ p q ↔ p < q := fun ρ p q => by
          rw [hT.den ρ]; simp only [Tm.den, Tm.argDen]
          rw [Prim.den_of_sym hr.1 hr.2, Prim.den_cmpRelRow, hu.den ρ]
          simp [ltDen_iff, Tm.den, ltAt]
        have hc0 := Arr.read_sound _ _ hc
        have hR : ∀ w', (∃ e, rep R w' e) ↔ w' = c := fun w' => by
          constructor
          · rintro ⟨e, j, hj, -⟩; rw [← hj, hc0]; exact congrArg R.key.get (Fin.ext (by omega))
          · rintro rfl; exact ⟨R.val.row ⟨0, by omega⟩, ⟨0, by omega⟩, hc0.symm, rfl⟩
        have hSd : ∀ ρ (v : Int64), (∃ e, S.den ρ v e) ↔ if lt then c < v else v < c := fun ρ v => by
          have hac : (∃ e, S.den ρ v e) ↔ a.den ρ v c := by
            simp only [hS.den ρ, Tm.den, hb.den ρ]
            constructor
            · rintro ⟨e, w', h1, h2⟩; exact (hR w').1 ⟨e, h2⟩ ▸ h1
            · intro h; obtain ⟨e, he⟩ := (hR c).2 rfl; exact ⟨e, c, h, he⟩
          rw [hac]
          rcases ha with ⟨rfl, a', h1, h2⟩ | ⟨rfl, h1⟩
          · simp only [h1.den ρ, Tm.den, h2.den ρ, if_true]; exact hTd ρ c v
          · simp only [h1.den ρ, Bool.false_eq_true, if_false]; exact hTd ρ v c
        have hbit : ∀ i : Fin n.toNat, ((Enc.raw .i64 n m)[i.1]?.getD 0 ≠ 0 ↔ if lt then c < x.row i else x.row i < c) ∧
            (Enc.raw .i64 n m)[i.1]?.getD 0 < 2 := fun i => by
          have e := hmw i i.2
          rw [Vals.row_atom, Arr.get_i64]
          cases lt <;> simp only [Op.eval, Except.ok.injEq, Bool.false_eq_true, if_false, if_true] at e <;> rw [← e] <;>
            simp only [Op.w, Op.i, Int64.toInt64_toUInt64] <;> split <;> simp_all
        refine ⟨fun m' hm' i hi => ?_, fun ρ i b' => ?_⟩
        · cases hm'; exact (hbit ⟨i, hi⟩).2
        · rw [hden, hSd]; simp only [Option.elim]; rw [(hbit i).1]
          exact ⟨fun ⟨e, h⟩ => ⟨h, e⟩, fun ⟨h, e⟩ => ⟨e, h⟩⟩
      · rename_i hcl
        obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨⟨z, m⟩, hz, hf⟩ := GenK.bind_ok hf
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨h0, hS⟩ := ihS hg x hz
        exact ⟨h0, fun ρ i b => by simp only [hden, hS]; simp [and_comm, eq_comm]⟩
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨⟨z, m⟩, hz, hf⟩ := GenK.bind_ok hf
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
      obtain ⟨h0, hS⟩ := ihS hg x hz
      exact ⟨h0, fun ρ i b => by simp only [hden, hS]; simp [and_comm, eq_comm]⟩
  case case3 b hb ihb =>
    intro f h n x y mo hf
    rw [Tm.filt?, if_pos hb] at h
    obtain ⟨h0, hr⟩ := ihb h x hf
    exact ⟨h0, fun ρ i c => hr (Val.args [] []) i c⟩
  case case4 hb =>
    intro f h
    rw [Tm.filt?, if_neg hb] at h; cases h
  case case5 t h1 h2 h3 =>
    intro f h n x y mo hf
    rw [Tm.filt?.eq_4 _ _ t h1 h2 h3] at h
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf
    exact ⟨fun _ h => (nomatch h), fun ρ i b => by simp [(Tm.sel?_spec t hg x).2 ρ i b]⟩

/-- **`filterPos` is `filterBy`'s definition** `dom(X) asc(pull(X, P)) X`, `X = rep x`, where `m` keeps row `i` exactly
where `P` relates `x`'s value there: the keys are the positions (`keysArePos_pos`), the kept rows the ascending list `L`
(`whereCol_spec`, or every row), and `asc` numbers `L` in its order, the one ascending list of its elements
(`lt_sorted_unique`), so row `c` of the answer is row `L[c]` of `x` (`ValsB.gather_row`) at key `c` (`Arr.pos_get`). -/
theorem Tab.filterPos_spec {B : Obj} {m : (n : USize) → Vals B n → Except String (Vals B n × Option Enc)}
    {x T : Tab .long B} (P : _root_.Rel B.El B.El)
    (hm : ∀ y mo, m x.n x.val = .ok (y, mo) → (∀ a, mo = some a → ∀ i < x.n.toNat, (Enc.raw .i64 x.n a)[i]?.getD 0 < 2) ∧
      ∀ i : Fin x.n.toNat, (∃ c, P (x.val.row i) c) ↔ mo.elim True fun a => (Enc.raw .i64 x.n a)[i.1]?.getD 0 ≠ 0)
    (h : Tab.filterPos m x = .ok (some T)) :
    rep T = ((𝟙 _ ⊓ rep x ≫ (rep x)°) ≫ ascDen .long fun j => ∃ c, (𝟙 _ ⊓ (rep x ≫ P) ≫ (rep x ≫ P)°) j c) ≫ rep x := by
  unfold Tab.filterPos at h
  by_cases hn : 2 ^ 63 ≤ x.n.toNat
  · rw [if_pos hn] at h; cases h
  rw [if_neg hn] at h
  obtain ⟨kb, hk, h⟩ := GenK.bind_ok h
  cases kb
  · simp [pure, Except.pure] at h
  obtain ⟨⟨y, mo⟩, hym, h⟩ := GenK.bind_ok h
  obtain ⟨hm01, hmP⟩ := hm y mo hym
  have hn' : x.n.toNat < 2 ^ 63 := by omega
  have toI : ∀ i < x.n.toNat, (Int64.ofNat i).toInt = i := fun i hi => Int64.toInt_ofNat_of_lt (by omega)
  have ofI : ∀ i j, i < x.n.toNat → j < x.n.toNat → (Int64.ofNat i = Int64.ofNat j → i = j) := fun i j hi hj e => by
    have := congrArg Int64.toInt e; rw [toI i hi, toI j hj] at this; exact_mod_cast this
  have hX : ∀ j v, rep x j v ↔ ∃ i : Fin x.n.toNat, Int64.ofNat i.1 = j ∧ x.val.row i = v := fun j v => by
    have hkey : ∀ i : Fin x.n.toNat, x.key.row i = Int64.ofNat i.1 := fun i =>
      Int64.toInt_inj.1 (by rw [Tab.keysArePos_pos hk hn' i, toI i.1 i.2])
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, (hkey i).symm.trans h1, h2⟩, fun ⟨i, h1, h2⟩ => ⟨i, (hkey i).trans h1, h2⟩⟩
  -- the definition at `j`, `v`: `j = c`, `v` the value at row `L[c]`, for any ascending `L` of the rows `P` keeps
  have core : ∀ L : List Nat, L.Pairwise (· < ·) → (∀ i, i ∈ L ↔ ∃ h : i < x.n.toNat, ∃ c, P (x.val.row ⟨i, h⟩) c) →
      ∀ j v, (((𝟙 _ ⊓ rep x ≫ (rep x)°) ≫ ascDen .long fun j => ∃ c, (𝟙 _ ⊓ (rep x ≫ P) ≫ (rep x ≫ P)°) j c) ≫
        rep x) j v ↔ ∃ c, ∃ hc : c < L.length, ∃ i : Fin x.n.toNat, L[c] = i.1 ∧ Int64.ofNat c = j ∧ x.val.row i = v := by
    intro L hs hL j v
    have hLn : ∀ c (hc : c < L.length), L[c] < x.n.toNat := fun c hc => ((hL _).1 (List.getElem_mem hc)).1
    have hlen : L.length ≤ x.n.toNat := by
      rw [← List.toFinset_card_of_nodup (hs.imp ne_of_lt)]
      simpa using Finset.card_le_card (s := L.toFinset) (t := Finset.range x.n.toNat)
        fun a ha => Finset.mem_range.2 ((hL a).1 (List.mem_toFinset.1 ha)).1
    have hp : ∀ j, (∃ c, (𝟙 _ ⊓ (rep x ≫ P) ≫ (rep x ≫ P)°) j c) ↔ ∃ i ∈ L, Int64.ofNat i = j := fun j => by
      simp only [dom_apply]
      constructor
      · rintro ⟨_, -, d, w, hw, hP⟩
        obtain ⟨i, rfl, rfl⟩ := (hX _ _).1 hw
        exact ⟨i, (hL i).2 ⟨i.2, d, hP⟩, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨hi', d, hP⟩ := (hL i).1 hi
        exact ⟨_, rfl, d, _, (hX _ _).2 ⟨⟨i, hi'⟩, rfl, rfl⟩, hP⟩
    have hsorted : (L.map Int64.ofNat).Pairwise (Obj.lt .long) := by
      refine List.pairwise_map.2 (hs.imp_of_mem fun ha hb hab => ?_)
      have ha' := (hL _).1 ha; have hb' := (hL _).1 hb
      rw [Obj.lt_atom .i64, Int64.lt_iff_toInt_lt, toI _ ha'.1, toI _ hb'.1]; exact_mod_cast hab
    have hasc : ∀ j j', ascDen .long (fun j => ∃ c, (𝟙 _ ⊓ (rep x ≫ P) ≫ (rep x ≫ P)°) j c) j j' ↔
        ∃ k, ∃ hk : k < L.length, j = Int64.ofNat k ∧ j' = Int64.ofNat L[k] := fun j j' => by
      unfold ascDen
      simp only [hp]
      constructor
      · rintro ⟨ys, hys, hm, k, hk, rfl⟩
        obtain rfl := lt_sorted_unique hys hsorted fun b => (hm b).trans List.mem_map.symm
        obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.1 hk
        rw [List.length_map] at hk'
        exact ⟨k, hk', rfl, by rw [← e, List.getElem_map]⟩
      · rintro ⟨k, hk, rfl, rfl⟩
        exact ⟨L.map Int64.ofNat, hsorted, fun b => List.mem_map, k, by simp [hk], rfl⟩
    constructor
    · rintro ⟨j', ⟨j'', hD, ha⟩, hx⟩
      obtain ⟨rfl, -⟩ := (dom_apply _ _ _).1 hD
      obtain ⟨k, hk, rfl, rfl⟩ := (hasc _ _).1 ha
      obtain ⟨i, hi, rfl⟩ := (hX _ _).1 hx
      exact ⟨k, hk, i, (ofI _ _ i.2 (hLn k hk) hi).symm, rfl, rfl⟩
    · rintro ⟨k, hk, i, hi, rfl, rfl⟩
      have hkn : k < x.n.toNat := by omega
      exact ⟨Int64.ofNat L[k], ⟨Int64.ofNat k, (dom_apply _ _ _).2 ⟨rfl, x.val.row ⟨k, hkn⟩,
        (hX _ _).2 ⟨⟨k, hkn⟩, rfl, rfl⟩⟩, (hasc _ _).2 ⟨k, hk, rfl, rfl⟩⟩, (hX _ _).2 ⟨i, by rw [hi], rfl⟩⟩
  cases mo with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    funext j v; apply propext
    rw [core (List.range x.n.toNat) List.pairwise_lt_range fun i => by simp [hmP], hX]
    constructor
    · rintro ⟨i, h1, h2⟩; exact ⟨i, by simp, i, by simp, h1, h2⟩
    · rintro ⟨c, hc, i, hci, h1, h2⟩
      simp only [List.getElem_range] at hci; subst hci; exact ⟨i, h1, h2⟩
  | some a =>
    dsimp only at h
    obtain ⟨⟨k, sel⟩, hw, h⟩ := GenK.bind_ok h
    obtain ⟨Pk, hP, h⟩ := GenK.bind_ok h
    obtain ⟨v, hv, h⟩ := GenK.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    have hL := whereCol_spec hw (hm01 a rfl)
    have hsz := whereCol_size hw
    have hLc : ∀ c (hc : c < k.toNat), ((Enc.raw .i64 k sel).toList.map UInt64.toNat)[c]'(by simp [hsz, hc]) =
        ((Enc.raw .i64 k sel)[c]?.getD 0).toNat := fun c hc => by
      simp [Array.getElem?_eq_getElem (show c < (Enc.raw .i64 k sel).size by omega)]
    funext j w; apply propext
    rw [core ((Enc.raw .i64 k sel).toList.map UInt64.toNat) (by rw [hL]; exact List.pairwise_lt_range.filter _) fun i => by
      rw [hL, List.mem_filter, List.mem_range]; simp [hmP]]
    constructor
    · rintro ⟨c, rfl, rfl⟩
      obtain ⟨i, hi, hrow⟩ := ValsB.gather_row x.val hv c
      exact ⟨c, by simp [hsz], i, by rw [hLc c c.2, hi], by rw [Vals.row_atom, Arr.pos_get hP c, UInt64.toInt64_ofNat'], hrow.symm⟩
    · rintro ⟨c, hc, i, hci, rfl, rfl⟩
      have hck : c < k.toNat := by simpa [hsz] using hc
      obtain ⟨i', hi', hrow⟩ := ValsB.gather_row x.val hv ⟨c, hck⟩
      have : i' = i := Fin.ext (by rw [← hi', ← hci, hLc c hck])
      subst this
      exact ⟨⟨c, hck⟩, by rw [Vals.row_atom, Arr.pos_get hP _, UInt64.toInt64_ofNat'], hrow⟩

/-- **`filterPos` keeps `Tab.WF`**: the kept rows are `x`'s values gathered (`Vals.gather_wf`) beside the positions. -/
theorem Tab.filterPos_wf {B : Obj} {m : (n : USize) → Vals B n → Except String (Vals B n × Option Enc)}
    {x T : Tab .long B} (h : Tab.filterPos m x = .ok (some T)) (wx : x.WF) : T.WF := by
  unfold Tab.filterPos at h
  by_cases hn : 2 ^ 63 ≤ x.n.toNat
  · rw [if_pos hn] at h; cases h
  rw [if_neg hn] at h
  obtain ⟨kb, -, h⟩ := GenK.bind_ok h
  cases kb
  · simp [pure, Except.pure] at h
  obtain ⟨⟨y, mo⟩, -, h⟩ := GenK.bind_ok h
  cases mo with
  | none => simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h; exact wx
  | some a =>
    dsimp only at h
    obtain ⟨⟨k, sel⟩, -, h⟩ := GenK.bind_ok h
    obtain ⟨Pk, -, h⟩ := GenK.bind_ok h
    obtain ⟨v, hv, h⟩ := GenK.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
    exact ⟨trivial, Vals.gather_wf hv wx.2⟩

/-- **`filterBy`'s body means its definition** `dom(X) asc(pull(X, P)) X` with `X`, `P` bound at `kx`, `kp`: each
    row by its symbol (`Prim.den_of_sym`), each variable read back where it was bound (`kp ≠ kx`). -/
theorem Tm.FilterBody.den {B : Obj} {kp kx : Nat} {b : Tm .long B} (hb : Tm.FilterBody kp kx b)
    (P : _root_.Rel B.El B.El) (X : _root_.Rel Obj.long.El B.El) :
    b.den (Val.args [kp, kx] [⟨B, B, P⟩, ⟨.long, B, X⟩]) =
      ((𝟙 _ ⊓ X ≫ X°) ≫ ascDen .long fun j => ∃ c, (𝟙 _ ⊓ (X ≫ P) ≫ (X ≫ P)°) j c) ≫ X := by
  obtain ⟨hne, hd, ha, hp⟩ := hb
  have hx : Val.args [kp, kx] [⟨B, B, P⟩, ⟨.long, B, X⟩] kx .long B = X := by
    simp [Val.args, Val.bind, Ne.symm hne]
  have hP : Val.args [kp, kx] [⟨B, B, P⟩, ⟨.long, B, X⟩] kp B B = P := by simp [Val.args, Val.bind]
  simp only [Tm.den, Tm.argDen, hx, hP]
  rw [Prim.den_of_sym hd.1 hd.2, Prim.den_domRow, Prim.den_of_sym hp.1 hp.2, Prim.den_pullRow,
    Prim.den_of_sym ha.1 ha.2, Prim.den_ascRow]

/-- **`Tm.filterGen` yields `Wf` codes**: `GenK.filterBy` answers a `filterPos` table of `xc`'s `WF` one
    (`Tab.filterPos_wf`), else `other xc`. -/
theorem Tm.filterGen_wf {A B C D : Obj} {f : Tm A B} {xc : Rel C D} {other : Rel C D → Rel A B} (hxw : xc.Wf)
    (ho : (other xc).Wf) : (Tm.filterGen f xc other).Wf := by
  unfold Tm.filterGen
  split
  · split
    · rename_i h
      obtain ⟨hA, hC, hBD, h1, h2⟩ := h
      subst hA hC hBD h1 h2
      dsimp only
      split
      · intro K _
        dsimp only
        split
        · rename_i x hx
          split
          · rename_i T hT
            exact Tab.filterPos_wf hT (hxw.runE Known.wf_empty hx)
          · exact ho
        · exact ho
      · exact ho
    · exact ho
  · exact ho

/-- **`Tm.filterGen` represents `f x`**: where it fuses, `X = ⟦x⟧` is `xc`'s table (`GenK.reps_iff` in the empty
    context), `p`'s mask keeps the rows `⟦p⟧` relates (`Tm.filt?_spec`), and the kept rows are the body's meaning
    (`Tab.filterPos_spec`, `Tm.FilterBody.den`); elsewhere it is `other xc`. -/
theorem Tm.filterGen_reps {A B C D : Obj} {f : Tm A B} {x : Tm C D} {xc : Rel C D} {other : Rel C D → Rel A B}
    (ρ : Val) (hx : ∀ K, K.WF → xc.Reps K (x.den ρ)) (hxw : xc.Wf)
    (ho : ∀ K, K.WF → (other xc).Reps K (f.argDen ρ [⟨C, D, x.den ρ⟩])) :
    ∀ K, K.WF → (Tm.filterGen f xc other).Reps K (f.argDen ρ [⟨C, D, x.den ρ⟩]) := by
  unfold Tm.filterGen
  split
  · split
    · rename_i h
      obtain ⟨hA, hC, hBD, h1, h2⟩ := h
      subst hA hC hBD h1 h2
      dsimp only
      split
      · rename_i hb m _ hm
        intro K hK
        show Rel.Reps K (match xc.runE {} with | .ok x => _ | .error _ => _) _
        split
        · rename_i X hX
          split
          · rename_i T hT
            have hXd : rep X = x.den ρ :=
              (GenK.agrees_empty ((GenK.reps_iff _ _ _).1 (hx {} Known.wf_empty) X hX)).symm
            intro a b _ _ _
            simp only [Tm.argDen]
            rw [hb.down.den, ← hXd, Tab.filterPos_spec _ (fun y mo hy => ?_) hT]
            obtain ⟨h0, hS⟩ := Tm.filt?_spec _ hm X.val hy
            exact ⟨h0, fun i => ⟨fun ⟨_, hc⟩ => ((hS ρ i _).1 hc).1, fun hi => ⟨_, (hS ρ i _).2 ⟨hi, rfl⟩⟩⟩⟩
          · exact ho K hK
        · exact ho K hK
      · exact ho
    · exact ho
  · exact ho

end Rel.Lang

