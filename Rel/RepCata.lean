module

public import Rel.Run.Cata
public import Rel.RepPack
public import Rel.RepCols
public import Rel.RepTabDiv
public import Rel.RepStruct

-- exposed: every def body is a spec a downstream `rfl`/`decide`/`simp` may unfold (PLAN W.8)
@[expose] public section

/-! `Tab.cataRounds` (`Rel/Run/Cata.lean`) on tables: the loop of a tree fold holds what its levels' steps hold. -/

namespace Rel

/-- The rounds `n - 1, …, 0` from `v` at a key: `St l k v v'` the step of level `l` at `k`. -/
def cataDen {K V : Obj} (St : Nat → K.El → V.El → V.El → Prop) (k : K.El) : Nat → V.El → V.El → Prop
  | 0, v, w => w = v
  | n + 1, v, w => ∃ v', St n k v v' ∧ cataDen St k n v' w

/-- **`Tab.cataRounds` holds the composite of its level steps**: each step `step l` is well-formed and holds `St l` per
key (`hstep`), so `n` rounds hold the chain `cataDen` from each value of `V`, key by key. -/
theorem Tab.cataRounds_holds {K V : Obj} {step : Nat → Tab K V → Except String (Tab K V)}
    (St : Nat → K.El → V.El → V.El → Prop)
    (hstep : ∀ l P T, step l P = .ok T → P.WF → T.WF ∧ ∀ k v', T.Holds k v' ↔ ∃ v, P.Holds k v ∧ St l k v v') :
    ∀ n P res, Tab.cataRounds step n P = .ok res → P.WF →
      res.WF ∧ ∀ k w, res.Holds k w ↔ ∃ v, P.Holds k v ∧ cataDen St k n v w
  | 0, P, res, h, wP => by
    simp only [Tab.cataRounds, pure, Except.pure] at h; cases h
    exact ⟨wP, fun k w => ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨v, hv, e⟩ => e ▸ hv⟩⟩
  | n + 1, P, res, h, wP => by
    simp only [Tab.cataRounds, bind, Except.bind_eq_ok'] at h
    obtain ⟨T, hT, T', hT', h⟩ := h
    obtain ⟨wT, hTh⟩ := hstep _ _ _ hT wP
    have wT' := Tab.pack_wf hT' wT
    obtain ⟨wres, ih⟩ := Tab.cataRounds_holds St hstep n T' res h wT'
    refine ⟨wres, fun k w => ?_⟩
    rw [ih k w]
    constructor
    · rintro ⟨v', hv', hd⟩
      obtain ⟨v, hv, hs⟩ := (hTh k v').1 ((Tab.pack_holds hT' wT k v').1 hv')
      exact ⟨v, hv, v', hs, hd⟩
    · rintro ⟨v, hv, v', hs, hd⟩
      exact ⟨v', (Tab.pack_holds hT' wT k v').2 ((hTh k v').2 ⟨v, hv, hs⟩), hd⟩


open Rel.Kernel Rel.Verify

/-- A boolean column's words read at `u1` are its `i64` words cut to the bit (`raw_u1_foR`: a `u1` column is a `foR`). -/
theorem raw_u1_arr {n : USize} (x : Arr .u1 n) (i : Fin n.toNat) :
    (Enc.raw .u1 n x.enc)[i.1]?.getD 0 = if x.get i then 1 else 0 := by
  obtain ⟨a, ha, e⟩ := Arr.get_u1 x i
  have hw : Enc.WF .u1 n x.enc := x.2.1
  cases hx : x.enc with
  | foR md pk =>
    rw [raw_u1_foR, Array.getElem?_map]
    rw [hx] at ha
    simp only [ha, Option.map_some, Option.getD_some, e]
    split <;> rfl
  | _ => rw [hx] at hw; simp [Enc.WF] at hw


/-- `Lang.PF.optEl` reads a band row's null as `inl` and a value as `inr`. -/
theorem Lang.PF.optEl_isLeft {a b : Bool} (f : Lang.PF Obj a) (g : Lang.PF Obj b) {t : QAtomicType}
    (h : Obj.band (f.app fun _ => .one) (g.app fun _ => .one) = some t) (v : Option (Rel.El t)) :
    (Lang.PF.optEl f g h v).isLeft = v.isNone := by
  -- `optEl` takes `Obj.band_some h` apart with a motive that ignores it
  have k : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
    fun _ p => by cases p; rfl
  unfold Lang.PF.optEl
  obtain ⟨hf, hg⟩ := Obj.band_some h
  cases g with
  | const A =>
    simp only [Lang.PF.app] at hg; subst hg
    cases f with
    | one => cases v <;> simp [k]
    | X => cases v <;> simp [k]
    | const B =>
      simp only [Lang.PF.app] at hf; subst hf
      cases v <;> simp [k]
    | sum _ _ _ => exact nomatch hf
    | prod _ _ _ => exact nomatch hf
  | one => exact nomatch hg
  | X => exact nomatch hg
  | sum _ _ _ => exact nomatch hg
  | prod _ _ _ => exact nomatch hg

/-- An `X + A` band row has one `X` place at the null and none at a value. -/
theorem Lang.PF.optEl_X_count {f : Lang.PF Obj false} {A : Obj} (k : Nat) (hf : f = Lang.PF.X k) {t : QAtomicType}
    (h : Obj.band (f.app fun _ => .one) ((Lang.PF.const A).app fun _ => .one) = some t) (v : Option (Rel.El t)) :
    Sum.elim (fun _ => 1) (fun _ => 0) (Lang.PF.optEl f (.const A) h v) = v.elim 1 (fun _ => 0) := by
  have e := Lang.PF.optEl_isLeft f (.const A) h v
  generalize Lang.PF.optEl f (.const A) h v = r at e ⊢
  cases v <;> cases r <;> simp_all

/-- `colConst n w` is `n` words `w`. -/
theorem colConst_get {n : USize} {w : UInt64} {e : Enc} (h : colConst n w = .ok e) :
    (Enc.raw .i64 n e).size = n.toNat ∧ ∀ i < n.toNat, (Enc.raw .i64 n e)[i]?.getD 0 = w := by
  rw [colConst_raw h]; exact ⟨by simp, fun i hi => by simp [hi]⟩

/-- **`Lang.PF.nX`'s words are the `X` counts of the shape rows** (`Lang.PF.Sh`'s count of the row `Lang.PF.row`), as
words (the count mod `2^64`). -/
theorem Lang.PF.nX_spec : {o b : Bool} → {F : Lang.PF Obj b} → {n : USize} → (c : Lang.PF.Cols o F n) → {e : Enc} →
    Lang.PF.nX c = .ok e → (Enc.raw .i64 n e).size = n.toNat ∧ ∀ i : Fin n.toNat,
      (Enc.raw .i64 n e)[i.1]?.getD 0 = UInt64.ofNat (F.Sh.2 (Lang.PF.row c i))
  | _, _, .one, n, _, e, h => by
    obtain ⟨s, r⟩ := colConst_get h
    exact ⟨s, fun i => by rw [r i i.2]; rfl⟩
  | _, _, .const _, n, _, e, h => by
    obtain ⟨s, r⟩ := colConst_get h
    exact ⟨s, fun i => by rw [r i i.2]; rfl⟩
  | _, _, .X _, n, _, e, h => by
    obtain ⟨s, r⟩ := colConst_get h
    exact ⟨s, fun i => by rw [r i i.2]; rfl⟩
  | _, _, .prod f g _, n, x, e, h => by
    simp only [Lang.PF.nX, bind, Except.bind_eq_ok'] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    obtain ⟨-, ra⟩ := Lang.PF.nX_spec x.1 ha
    obtain ⟨-, rb⟩ := Lang.PF.nX_spec x.2 hb
    obtain ⟨-, -, so, ro⟩ := colMap_raw h
    refine ⟨so, fun i => ?_⟩
    have := ro i.1 i.2
    simp only [Op.eval, Except.ok.injEq] at this
    rw [← this, ra i, rb i]
    simp [Lang.PF.row, Lang.PF.Sh, UInt64.ofNat_add]
  | _, _, .sum f g _, n, s, e, h => by
    rcases hv : scView _ s with ⟨hh, x⟩ | ⟨hh, tag, x, y⟩
    · cases f with
      | X _ =>
        simp only [Lang.PF.nX, hv, bind, Except.bind_eq_ok', pure, Except.pure] at h
        obtain ⟨r, hr, hre⟩ := h
        cases hre
        obtain ⟨sz, rr⟩ := kscan_null_chain (by simp [kscanStream]) hr
        refine ⟨sz, fun i => ?_⟩
        obtain ⟨w, hw, hwo⟩ := rr i.1 i.2
        simp only [chain, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hw
        subst hw
        simp only [hwo, Option.getD_some, if_neg (by decide : QAtomicType.i64 ≠ .u1)]
        cases g with
        | const A =>
          simp only [Lang.PF.row, hv, sumRowOf, Lang.PF.Sh, Opt.get_eq]
          have hb := foRNuls_bit n x.enc i.2
          by_cases hn : x.isNul i = true
          · rw [if_pos hn]
            have hn' : (foRNuls n x.enc)[i.1]? ≠ some 0 := fun e => by
              have := (Opt.isNul_eq_false x i).2 e; rw [this] at hn; exact Bool.noConfusion hn
            refine Eq.trans ?_ (congrArg UInt64.ofNat (Lang.PF.optEl_X_count _ rfl hh Option.none).symm)
            show _ = UInt64.ofNat 1
            obtain ⟨w, hw⟩ : ∃ w, (foRNuls n x.enc)[i.1]? = some w := ⟨_, by rw [hb]⟩
            rw [hw] at hb hn' ⊢
            simp only [Option.some.injEq, Option.getD_some] at hb ⊢
            by_cases h0 : w = 0
            · exact absurd (by rw [h0]) hn'
            · simp [h0] at hb; simpa using hb
          · rw [if_neg hn]
            refine Eq.trans ?_ (congrArg UInt64.ofNat (Lang.PF.optEl_X_count _ rfl hh _).symm)
            show _ = UInt64.ofNat 0
            have := (Opt.isNul_eq_false x i).1 (by simpa using hn)
            rw [this]; rfl
        | one => exact nomatch (Obj.band_some hh).2
        | X => exact nomatch (Obj.band_some hh).2
        | sum _ _ _ => exact nomatch (Obj.band_some hh).2
        | prod _ _ _ => exact nomatch (Obj.band_some hh).2
      | one | const _ =>
        simp only [Lang.PF.nX, hv] at h
        obtain ⟨sz, r⟩ := colConst_get h
        refine ⟨sz, fun i => ?_⟩
        rw [r i i.2]
        cases g with
        | const A =>
          simp only [Lang.PF.row, hv, sumRowOf, Lang.PF.Sh]
          cases Lang.PF.optEl _ _ hh _ <;> rfl
        | one => exact nomatch (Obj.band_some hh).2
        | X => exact nomatch (Obj.band_some hh).2
        | sum _ _ _ => exact nomatch (Obj.band_some hh).2
        | prod _ _ _ => exact nomatch (Obj.band_some hh).2
      | sum _ _ _ => exact nomatch (Obj.band_some hh).1
      | prod _ _ _ => exact nomatch (Obj.band_some hh).1
    · simp only [Lang.PF.nX, hv, bind, Except.bind_eq_ok'] at h
      obtain ⟨a, ha, w, hw, d₀, hd₀, d, hd, m, hm, h⟩ := h
      obtain ⟨-, ra⟩ := Lang.PF.nX_spec x ha
      obtain ⟨-, rb⟩ := Lang.PF.nX_spec y hd₀
      obtain ⟨-, -, -, rd⟩ := colMap_raw hd
      obtain ⟨-, -, -, rm⟩ := colMap_raw hm
      obtain ⟨-, -, so, ro⟩ := colMap_raw h
      refine ⟨so, fun i => ?_⟩
      obtain ⟨w', hw', hwo⟩ := colMap_first_chain hw i.1 i.2 (by simp [kscanStream])
      have hd' := rd i.1 i.2
      have hm' := rm i.1 i.2
      have ho' := ro i.1 i.2
      simp only [Op.eval, Except.ok.injEq] at hd' hm' ho'
      simp only [chain, List.foldlM_cons, List.foldlM_nil, Op.eval, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hw'
      rw [raw_u1_arr tag i] at hw'
      have hwi : (Enc.raw .i64 n w)[i.1]?.getD 0 = w' := by simp [hwo]
      rw [← ho', ← hm', ← hd', hwi, ← hw', ra i, rb i]
      simp only [Lang.PF.row, hv, sumRowOf]
      split <;> simp [Lang.PF.Sh]
      · rw [UInt64.add_comm]; exact UInt64.sub_add_cancel _ _

/-- `Arr.of` keeps the payload it accepts. -/
theorem Arr.of_enc {t : QAtomicType} {n : USize} {e : Enc} {w : String} {y : Arr t n} (h : Arr.of t n e w = .ok y) :
    y.enc = e := by
  unfold Arr.of at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- **`Lang.PF.childCount` is the number of `X` places of each shape row**: row `i` is `F`'s count of `Lang.PF.row c i`,
as an `i64` (the count mod `2^64`: a shape's count is not bounded below `2^63` for an arbitrary `F`). -/
theorem Lang.PF.childCount_spec {F : Lang.PF Obj true} {m : USize} (c : Lang.PF.Cols false F m) {y : Arr .i64 m}
    (h : Lang.PF.childCount c = .ok y) (i : Fin m.toNat) :
    y.get i = (UInt64.ofNat (F.Sh.2 (Lang.PF.row c i))).toInt64 := by
  simp only [Lang.PF.childCount, bind, Except.bind_eq_ok'] at h
  obtain ⟨e, he, hy⟩ := h
  rw [Arr.get_i64, Arr.of_enc hy, (Lang.PF.nX_spec c he).2 i]
/-! ### `rollF`: what its prologue computes

The first child of row `i` is the sum of the counts below it (`Lang.PF.cntAt`), the children's side `Bt` is `C` and one
null row. The total of the counts is `k`; it is read as a word, so it must be below `2^63` (`hs`): `rollF`'s own guard
bounds `n + k + 1` only, not the sum, which `n` rows of up to `|F|` places each could pass. -/

/-- The count of `X` places of shape row `m` of `S`, `0` past the last row. -/
def Lang.PF.cntAt {o b : Bool} {F : Lang.PF Obj b} {n : USize} (S : Lang.PF.Cols o F n) (m : Nat) : Nat :=
  if hm : m < n.toNat then F.Sh.2 (Lang.PF.row S ⟨m, hm⟩) else 0

theorem Tab.rollF_unfold {B : Obj} {b : Bool} {F : Lang.PF Obj b} {n k : USize} (S : Lang.PF.Cols false F n)
    (C : Vals B k) (R : Vals (F.app fun _ => B) n) (h : Tab.rollF S C = .ok R) (hC : Vals.WF C)
    (hs : ((List.range n.toNat).map (Lang.PF.cntAt S)).sum < 2 ^ 63) (h64 : System.Platform.numBits = 64) :
    ∃ (ix : Enc) (Bt : ValsB true B (k + 1)), Lang.PF.rollGo C Bt F ix S = .ok R ∧
      (∀ i : Fin n.toNat, (Enc.raw .i64 n ix)[i.1]?.getD 0 = ((List.range i.1).map (Lang.PF.cntAt S)).sum.toUInt64) ∧
      ((List.range n.toNat).map (Lang.PF.cntAt S)).sum = k.toNat ∧
      ValsB.WFOn Bt (fun j => j.1 < k.toNat) ∧
      ∀ j : Fin (k + 1).toNat, ∀ hj : j.1 < k.toNat, ValsB.row Bt j = ValsB.row C ⟨j.1, hj⟩ := by
  unfold Tab.rollF at h
  simp only [bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i hg
  rw [Except.bind_eq_ok'] at h; obtain ⟨-, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨c, hc, h⟩ := h
  split at h; · cases h
  rename_i P hP
  split at h; · cases h
  rename_i htot
  rw [Except.bind_eq_ok'] at h; obtain ⟨-, -, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨z, hz, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨Bt, hBt, h⟩ := h
  rw [Except.bind_eq_ok'] at h; obtain ⟨ix, hix, h⟩ := h
  obtain ⟨-, wc⟩ := Lang.PF.nX_spec S hc
  have hw : ∀ g < n.toNat, (Enc.raw .i64 n c)[g]?.getD 0 = (Lang.PF.cntAt S g).toUInt64 := fun g hg => by
    rw [wc ⟨g, hg⟩]; simp only [Lang.PF.cntAt, dif_pos hg]
  have hPw := colPrefix_add_sum hP (Lang.PF.cntAt S) hw
  have hPf : ∃ md pk, P = .foR md pk := by
    unfold colPrefix at hP; simp only [bind, Except.bind] at hP; split at hP; · cases hP
    split at hP; · cases hP
    rename_i r hr; simp only [pure, Except.pure, Except.ok.injEq] at hP; subst hP
    exact kscan_foR hr
  have hK : n.toNat < 2 ^ 63 := by omega
  have hT : ((List.range n.toNat).map (Lang.PF.cntAt S)).sum = k.toNat := by
    have := lastCount_eq (colPrefix_closed hP).2.1 (colPrefix_closed hP).2.2 hPf hs
      (fun hk0 => by rw [hPw (n.toNat - 1) (by omega), Nat.sub_add_cancel hk0])
      (fun hk0 => by rw [hk0]; rfl)
    omega
  have hn1 : (k + 1).toNat = k.toNat + (1 : USize).toNat := by
    rw [USize.toNat_add, USize.toNat_one]
    refine Nat.mod_eq_of_lt ?_; rw [h64]; omega
  refine ⟨ix, Bt, h, fun i => ?_, hT, ?_, fun j hj => ?_⟩
  · have e := (colMap_raw hix).2.2.2 i.1 i.2
    rw [hPw i.1 i.2, hw i.1 i.2, sum_range_succ'] at e
    simp only [Op.eval, Except.ok.injEq] at e
    rw [← e, ← toUInt64_sub (by omega), Nat.add_sub_cancel]
  · have wB := ValsB.concat_wf hn1 hBt (Vals.lift_wf C hC) (Vals.zeros_ok B 1 z hz)
    refine (ValsB.WFOn_congr Bt fun j => ?_).1 wB
    by_cases hj : j.1 < k.toNat <;> simp [hj]
  · have := ValsB.concat_row hn1 (Vals.lift C) z hBt (Vals.lift_wf C hC) (Vals.zeros_ok B 1 z hz) j
      (by simp [hj])
    rw [this, dif_pos hj, Vals.lift_row]

/-- `min` on words below `2^63` is the unsigned minimum (`Op.eval` compares as `Int64`): the product case of `rollGo`
clamps `ix + nX` to `k` with it. -/
theorem Kernel.Op.eval_min {a x : UInt64} (ha : a.toNat < 2 ^ 63) (hx : x.toNat < 2 ^ 63) :
    Kernel.Op.eval .min a x = .ok (if x.toNat < a.toNat then x else a) := by
  have : (Kernel.Op.i x < Kernel.Op.i a) ↔ x.toNat < a.toNat := by
    simp only [Kernel.Op.i, Int64.lt_iff_toInt_lt, UInt64.toInt64]
    simp only [Int64.toInt, BitVec.toInt]
    have e1 : ({ toUInt64 := x } : Int64).toBitVec.toNat = x.toNat := rfl
    have e2 : ({ toUInt64 := a } : Int64).toBitVec.toNat = a.toNat := rfl
    rw [e1, e2]
    split <;> split <;> omega
  show (Except.ok (if Kernel.Op.i x < Kernel.Op.i a then x else a) : Except String UInt64) = _
  simp only [this]

end Rel
