module

public import Rel.Run.Cata
public import Rel.RepPack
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

/-! ### `rollF` per row: the counts

`Lang.PF.rollCnt` writes, at row `i`, the count of `X` places of the shape row `i` (`G.Sh.2 (Lang.PF.row S i)`), as a
word; the sum's `a + tag·(b - a)` is `a` or `b` by the tag's bit. -/

open Rel.Kernel Rel.Verify

/-- A band row `1 + t` (`optEl`) of a sum whose left summand is no `X` place holds no `X` place. -/
theorem Lang.PF.optEl_cnt {a b : Bool} (f : Lang.PF Obj a) (g : Lang.PF Obj b) (hX : f.isX = false) {t : QAtomicType}
    (h : Obj.band (f.app fun _ => .one) (g.app fun _ => .one) = some t) (v : Option (Obj.atom t).El) :
    Sum.elim f.Sh.2 g.Sh.2 (Lang.PF.optEl f g h v) = 0 := by
  -- `optEl` takes `Obj.band_some h` apart with a motive that ignores it (as `Lang.PF.optEl_inj`)
  have k : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
    fun _ p => by cases p; rfl
  obtain ⟨hf, hg⟩ := Obj.band_some h
  cases g <;> simp only [Lang.PF.app, reduceCtorEq] at hg
  subst hg
  cases f <;> simp only [Lang.PF.app, reduceCtorEq] at hf
  all_goals (try subst hf)
  all_goals (try simp only [Lang.PF.isX, Bool.true_eq_false] at hX)
  all_goals (unfold Lang.PF.optEl; cases v <;> simp [k, Lang.PF.Sh])

/-- `colConst n w` reads `w` at every row. -/
theorem colConst_word {n : USize} {w : UInt64} {e : Enc} (h : colConst n w = .ok e) (i : Fin n.toNat) :
    (Enc.raw .i64 n e)[i.1]?.getD 0 = w := by
  rw [colConst_raw h, Array.getElem?_replicate, if_pos i.2]; rfl

/-- **`Lang.PF.rollCnt`**: a plain column whose row `i` is the number of `X` places of the shape row `i`. -/
theorem Lang.PF.rollCnt_spec : {o b : Bool} → {G : Lang.PF Obj b} → {n : USize} → (S : Lang.PF.Cols o G n) →
    (c : Enc) → Lang.PF.rollCnt S = .ok c → Enc.WF .i64 n c ∧ hasNul c = false ∧
      ∀ i : Fin n.toNat, (Enc.raw .i64 n c)[i.1]?.getD 0 = (G.Sh.2 (Lang.PF.row S i)).toUInt64
  | _, _, .one, n, _, c, h => by
    simp only [Lang.PF.rollCnt] at h
    exact ⟨(colConst_plain h).1, (colConst_plain h).2, fun i => colConst_word h i⟩
  | _, _, .const _, n, _, c, h => by
    simp only [Lang.PF.rollCnt] at h
    exact ⟨(colConst_plain h).1, (colConst_plain h).2, fun i => colConst_word h i⟩
  | _, _, .X _, n, _, c, h => by
    simp only [Lang.PF.rollCnt] at h
    exact ⟨(colConst_plain h).1, (colConst_plain h).2, fun i => colConst_word h i⟩
  | _, _, .prod f g _, n, x, c, h => by
    simp only [Lang.PF.rollCnt, bind] at h
    rw [Except.bind_eq_ok'] at h; obtain ⟨a, ha, h⟩ := h
    rw [Except.bind_eq_ok'] at h; obtain ⟨b, hb, h⟩ := h
    obtain ⟨-, -, wa⟩ := Lang.PF.rollCnt_spec x.1 a ha
    obtain ⟨-, -, wb⟩ := Lang.PF.rollCnt_spec x.2 b hb
    refine ⟨(colMap_closed (by lockstep) h).2.1, (colMap_closed (by lockstep) h).2.2, fun i => ?_⟩
    have e := (colMap_raw h).2.2.2 i.1 i.2
    simp only [Op.eval, wa i, wb i, Except.ok.injEq] at e
    show _ = (f.Sh.2 (Lang.PF.row x.1 i) + g.Sh.2 (Lang.PF.row x.2 i)).toUInt64
    rw [← e]; exact (UInt64.ofNat_add _ _).symm
  | _, _, .sum f g _, n, s, c, h => by
    rcases hv : scView _ s with ⟨hb, x⟩ | ⟨hb, tag, x, y⟩
    · simp only [Lang.PF.rollCnt, hv] at h
      rcases hX : f.isX
      · simp only [hX, Bool.false_eq_true, if_false] at h
        refine ⟨(colConst_plain h).1, (colConst_plain h).2, fun i => ?_⟩
        rw [colConst_word h i]
        simp only [Lang.PF.row, hv, sumRowOf, Lang.PF.Sh]
        rw [Lang.PF.optEl_cnt f g hX hb]; rfl
      · simp only [hX, if_true] at h; cases h
    · simp only [Lang.PF.rollCnt, hv, bind] at h
      rw [Except.bind_eq_ok'] at h; obtain ⟨a, ha, h⟩ := h
      rw [Except.bind_eq_ok'] at h; obtain ⟨b, hb', h⟩ := h
      rw [Except.bind_eq_ok'] at h; obtain ⟨d, hd, h⟩ := h
      rw [Except.bind_eq_ok'] at h; obtain ⟨m, hm, h⟩ := h
      obtain ⟨-, -, wa⟩ := Lang.PF.rollCnt_spec x a ha
      obtain ⟨-, -, wb⟩ := Lang.PF.rollCnt_spec y b hb'
      refine ⟨(colMap_closed (by lockstep) h).2.1, (colMap_closed (by lockstep) h).2.2, fun i => ?_⟩
      have e₁ := (colMap_raw hd).2.2.2 i.1 i.2
      have e₂ := (colMap_raw hm).2.2.2 i.1 i.2
      have e₃ := (colMap_raw h).2.2.2 i.1 i.2
      obtain ⟨w, hw, hwt⟩ := Arr.get_u1 tag i
      simp only [Op.eval, wa i, wb i, hw, Option.getD_some, Except.ok.injEq] at e₁ e₂ e₃
      rw [← e₃, ← e₂, ← e₁, hwt]
      simp only [Lang.PF.row, hv, sumRowOf]
      cases tag.get i <;> simp
      apply UInt64.toBitVec_inj.1
      simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
      bv_omega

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
  obtain ⟨-, -, wc⟩ := Lang.PF.rollCnt_spec S c hc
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

end Rel
