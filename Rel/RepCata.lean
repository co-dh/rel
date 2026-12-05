module

public import Rel.Rep
public import Rel.Run.Cata
public import Rel.RepPack
public import Rel.RepCols
public import Rel.RepTabDiv
public import Rel.RepStruct
public import Rel.Lang.Laws.Lambek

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

/-- Rounds `n-1, …, 0` of a global step: `Step l` takes the relation `rep P` to `rep T`. -/
def cataRel {K V : Obj} (Step : Nat → Core.Rel K.El V.El → Core.Rel K.El V.El) :
    Nat → Core.Rel K.El V.El → Core.Rel K.El V.El
  | 0, X => X
  | n + 1, X => cataRel Step n (Step n X)

/-- **`Tab.cataRounds` at the state level**: each `step l` is well-formed and takes `rep P` to `Step l (rep P)`
(`Step l` reads other keys too), so `n` rounds take `rep P` to `cataRel Step n (rep P)`. -/
theorem Tab.cataRounds_rel {K V : Obj} {step : Nat → Tab K V → Except String (Tab K V)}
    (Step : Nat → Core.Rel K.El V.El → Core.Rel K.El V.El)
    (hstep : ∀ l P T, step l P = .ok T → P.WF → T.WF ∧ Rep.rep T = Step l (Rep.rep P)) :
    ∀ n P res, Tab.cataRounds step n P = .ok res → P.WF → res.WF ∧ Rep.rep res = cataRel Step n (Rep.rep P)
  | 0, P, res, h, wP => by
    simp only [Tab.cataRounds, pure, Except.pure] at h; cases h
    exact ⟨wP, rfl⟩
  | n + 1, P, res, h, wP => by
    simp only [Tab.cataRounds, bind, Except.bind_eq_ok'] at h
    obtain ⟨T, hT, T', hT', h⟩ := h
    obtain ⟨wT, hTr⟩ := hstep _ _ _ hT wP
    have wT' := Tab.pack_wf hT' wT
    obtain ⟨wres, ih⟩ := Tab.cataRounds_rel Step hstep n T' res h wT'
    refine ⟨wres, ?_⟩
    have : Rep.rep T' = Rep.rep T := funext fun k => funext fun v => propext (Tab.pack_holds hT' wT k v)
    rw [ih, this, hTr]; rfl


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

/-- **`Lang.PF.childCount` is the number of `X` places of each shape row**: row `i` is `F`'s count of `Lang.PF.row c i`,
as an `i64` (the count mod `2^64`: a shape's count is not bounded below `2^63` for an arbitrary `F`). -/
theorem Lang.PF.childCount_spec {F : Lang.PF Obj true} {m : USize} (c : Lang.PF.Cols false F m) {y : Arr .i64 m}
    (h : Lang.PF.childCount c = .ok y) (i : Fin m.toNat) :
    y.get i = (UInt64.ofNat (F.Sh.2 (Lang.PF.row c i))).toInt64 := by
  unfold Lang.PF.childCount at h
  split at h
  · rename_i e he
    cases h
    rw [Arr.get_i64]; exact congrArg UInt64.toInt64 ((Lang.PF.nX_spec c he).2 i)
  · cases h
/-! ### `rollF`: what its prologue computes

The first child of row `i` is the sum of the counts below it (`Lang.PF.cntAt`), the children's side `Bt` is `C` and one
null row. The total of the counts is `k`; it is read as a word, so it must be below `2^63` (`hs`): `rollF`'s own guard
bounds `n + k + 1` only, not the sum, which `n` rows of up to `|F|` places each could pass. -/

/-- The count of `X` places of shape row `m` of `S`, `0` past the last row. -/
noncomputable def Lang.PF.cntAt {o b : Bool} {F : Lang.PF Obj b} {n : USize} (S : Lang.PF.Cols o F n) (m : Nat) : Nat :=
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
  obtain ⟨tot, hlast, h⟩ := Except.bind_eq_ok'.1 h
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
      (fun hk0 => by rw [hk0]; rfl) hlast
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

/-! The level structure of a preorder forest (architecture §8.7.1), on its `(depth, arity)` rows: the combinatorial
core `Tab.levels` (`Rel/Run/Cata.lean`) computes with kernels. -/

/-- One row `x = (depth, arity)` of `depthBadAt`'s scan on the owing stack `st` (innermost first): the open ancestors
owing none are closed, `x`'s depth must be the count still open; `x` then owes its arity, its parent one child less. -/
def depthStep (st : List Nat) (x : Nat × Nat) : Option (List Nat) :=
  let st := st.dropWhile (· == 0)
  if x.1 = st.length then some (x.2 :: match st with | [] => [] | k :: r => (k - 1) :: r) else none

/-- `depthStep` over the rows `xs`: the stack at the end, `none` at the first row whose depth is wrong. -/
def depthRun : List Nat → List (Nat × Nat) → Option (List Nat)
  | st, [] => some st
  | st, x :: xs => (depthStep st x).bind (depthRun · xs)

/-- Rows `(depth, arity)` in preorder that are trees one after another with the depths their arities give: the scan
passes and nothing is owed at the end. -/
def DepthForest (xs : List (Nat × Nat)) : Prop := ∃ st, depthRun [] xs = some st ∧ st.sum = 0

/-- The positions of `xs` at depth `k`, in order: level `k`. -/
def levelOf (xs : List (Nat × Nat)) (k : Nat) : List Nat :=
  (List.range xs.length).filter fun i => (xs.getD i (0, 0)).1 == k

/-- The parent of position `j`: the last position before it one level up. -/
def parentOf (xs : List (Nat × Nat)) (j : Nat) : Option Nat :=
  ((List.range j).filter fun i => (xs.getD i (0, 0)).1 + 1 == (xs.getD j (0, 0)).1).getLast?

theorem depthRun_append : ∀ (st : List Nat) (xs ys : List (Nat × Nat)),
    depthRun st (xs ++ ys) = (depthRun st xs).bind (depthRun · ys)
  | st, [], ys => by simp [depthRun]
  | st, x :: xs, ys => by
    simp only [List.cons_append, depthRun]
    cases depthStep st x <;> simp [depthRun_append _ xs ys]

theorem getD_snoc {xs : List (Nat × Nat)} {x : Nat × Nat} {i : Nat} (h : i < xs.length) :
    (xs ++ [x]).getD i (0, 0) = xs.getD i (0, 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem levelOf_snoc (xs : List (Nat × Nat)) (x : Nat × Nat) (k : Nat) :
    levelOf (xs ++ [x]) k = levelOf xs k ++ if x.1 = k then [xs.length] else [] := by
  unfold levelOf
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · exact List.filter_congr fun i hi => by rw [getD_snoc (List.mem_range.1 hi)]
  · by_cases h : x.1 = k <;> simp [List.getD_eq_getElem?_getD, h]

theorem lt_of_mem_levelOf {xs : List (Nat × Nat)} {k i : Nat} (h : i ∈ levelOf xs k) : i < xs.length :=
  List.mem_range.1 (List.mem_filter.1 h).1

theorem parentOf_snoc {xs : List (Nat × Nat)} {x : Nat × Nat} {j : Nat} (h : j < xs.length) :
    parentOf (xs ++ [x]) j = parentOf xs j := by
  unfold parentOf
  rw [getD_snoc h]
  exact congrArg _ (List.filter_congr fun i hi => by rw [getD_snoc (by have := List.mem_range.1 hi; omega)])

theorem parentOf_last (xs : List (Nat × Nat)) (x : Nat × Nat) :
    parentOf (xs ++ [x]) xs.length = if x.1 = 0 then none else (levelOf xs (x.1 - 1)).getLast? := by
  unfold parentOf levelOf
  have e : (xs ++ [x]).getD xs.length (0, 0) = x := by simp [List.getD_eq_getElem?_getD]
  rw [e]
  split
  · rename_i h; rw [h]; simp
  · rename_i h
    congr 1
    exact List.filter_congr fun i hi => by
      rw [getD_snoc (List.mem_range.1 hi)]; apply Bool.eq_iff_iff.2; simp only [beq_iff_eq]; omega

theorem getD_rev_cons (v : Nat) (s : List Nat) (k : Nat) :
    (v :: s).reverse.getD k 0 = if k < s.length then s.reverse.getD k 0 else if k = s.length then v else 0 := by
  simp only [List.reverse_cons, List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [List.getElem?_append_left (by simpa using h)]
  · rename_i h
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_reverse]
    split
    · rename_i h'; subst h'; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Closing the levels that owe nothing changes no level's count. -/
theorem getD_rev_dropZ : ∀ (st : List Nat) (k : Nat), st.reverse.getD k 0 =
    if k < (st.dropWhile (· == 0)).length then (st.dropWhile (· == 0)).reverse.getD k 0 else 0
  | [], k => by simp
  | v :: st, k => by
    by_cases hv : v = 0
    · subst hv
      have e : (0 :: st).dropWhile (· == 0) = st.dropWhile (· == 0) := by simp
      have hl := (List.dropWhile_suffix (p := (· == 0)) (l := st)).length_le
      rw [e, getD_rev_cons, getD_rev_dropZ st k]
      (repeat' split) <;> omega
    · have e : (v :: st).dropWhile (· == 0) = v :: st := by simp [hv]
      rw [e, getD_rev_cons]
      simp only [List.length_cons]
      (repeat' split) <;> omega

theorem dropZ_head : ∀ (st : List Nat) (t : Nat) (r : List Nat), st.dropWhile (· == 0) = t :: r → t ≠ 0
  | [], _, _, h => by simp at h
  | v :: st, t, r, h => by
    by_cases hv : v = 0
    · subst hv; exact dropZ_head st t r (by simpa [List.dropWhile_cons] using h)
    · have e : (v :: st).dropWhile (· == 0) = v :: st := by simp [hv]
      rw [e] at h; injection h with h1; omega

/-- The step's stack, read by level (`st.reverse.getD k 0`, the children level `k`'s last node still owes): the new
row's level `d` owes its arity, the level above one less (it owed at least one), every other level as before, and the
levels from `d` down owed nothing before. -/
theorem depthStep_owe {st st2 : List Nat} {d a : Nat} (h : depthStep st (d, a) = some st2) :
    st2.reverse.getD d 0 = a ∧ (∀ k, d < k → st2.reverse.getD k 0 = 0) ∧ (∀ k, d ≤ k → st.reverse.getD k 0 = 0) ∧
      (∀ k, k + 1 < d → st2.reverse.getD k 0 = st.reverse.getD k 0) ∧
      (∀ k, k + 1 = d → 1 ≤ st.reverse.getD k 0 ∧ st2.reverse.getD k 0 = st.reverse.getD k 0 - 1) ∧
      d ≤ st.length ∧ st2.length = d + 1 := by
  unfold depthStep at h
  simp only at h
  split at h
  · rename_i hd
    simp only [Option.some.injEq] at h
    subst h
    have hold := getD_rev_dropZ st
    have hlen : (st.dropWhile (· == 0)).length ≤ st.length := (List.dropWhile_suffix _).length_le
    have hne := dropZ_head st
    generalize st.dropWhile (· == 0) = S at hold hlen hd hne
    subst hd
    rcases S with _ | ⟨t, r⟩
    · simp only [List.length_nil] at hold hlen ⊢
      refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, hlen, by simp⟩ <;>
        simp only [getD_rev_cons, List.length_nil, hold, Nat.lt_irrefl, Nat.not_lt_zero, ↓reduceIte] <;>
        (repeat' split) <;> omega
    · have ht := hne t r rfl
      simp only [List.length_cons] at hold hlen ⊢
      refine ⟨?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, hlen, by simp⟩ <;>
        simp only [getD_rev_cons, List.length_cons, hold, Nat.lt_irrefl, ↓reduceIte] <;> (repeat' split) <;> omega
  · simp at h

theorem sum_zero_iff {l : List Nat} : l.sum = 0 ↔ ∀ v ∈ l, v = 0 := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih, Nat.add_eq_zero_iff]

/-- Closing the levels that owe nothing leaves the sum owed. -/
theorem dropZ_sum : ∀ st : List Nat, (st.dropWhile (· == 0)).sum = st.sum
  | [] => rfl
  | v :: st => by
    by_cases hv : v = 0
    · subst hv; simpa using dropZ_sum st
    · simp [hv]

/-- **The scan's invariant** over a prefix `xs`: each open level `p` has a node, and the children level `k` gives (each
node `i` its arity's worth of `some i`) are the parents of level `k + 1` so far followed by what level `k`'s last node
still owes. -/
theorem depthRun_levels (xs : List (Nat × Nat)) : ∀ st, depthRun [] xs = some st →
    (∀ p < st.length, levelOf xs p ≠ []) ∧ ∀ k,
      (levelOf xs k).flatMap (fun i => List.replicate (xs.getD i (0, 0)).2 (some i)) =
        (levelOf xs (k + 1)).map (parentOf xs) ++ List.replicate (st.reverse.getD k 0) (levelOf xs k).getLast? := by
  obtain ⟨ys, rfl⟩ : ∃ ys, xs = ys.reverse := ⟨xs.reverse, by simp⟩
  induction ys with
  | nil => intro st h; simp [depthRun] at h; subst h; simp [levelOf]
  | cons x ys ih =>
    rw [List.reverse_cons]
    generalize ys.reverse = xs at ih ⊢
    intro st2 h
    rw [depthRun_append] at h
    cases hr : depthRun [] xs with
    | none => simp [hr] at h
    | some st =>
      have h' : depthStep st x = some st2 := by simpa [hr, depthRun] using h
      obtain ⟨hD, hB⟩ := ih st hr
      obtain ⟨d, a⟩ := x
      obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := depthStep_owe h'
      have hf : ∀ l : List Nat, (∀ i ∈ l, i < xs.length) →
          l.flatMap (fun i => List.replicate ((xs ++ [(d, a)]).getD i (0, 0)).2 (some i)) =
            l.flatMap (fun i => List.replicate (xs.getD i (0, 0)).2 (some i)) := fun l hl => by
        induction l with
        | nil => rfl
        | cons i l ihl =>
          simp only [List.flatMap_cons]
          rw [getD_snoc (hl i (by simp)), ihl fun j hj => hl j (by simp [hj])]
      have hp : ∀ l : List Nat, (∀ i ∈ l, i < xs.length) →
          l.map (parentOf (xs ++ [(d, a)])) = l.map (parentOf xs) := fun l hl =>
        List.map_congr_left fun i hi => parentOf_snoc (hl i hi)
      have hn : (xs ++ [(d, a)]).getD xs.length (0, 0) = (d, a) := by simp [List.getD_eq_getElem?_getD]
      refine ⟨fun p hp' => ?_, fun k => ?_⟩
      · rw [levelOf_snoc]
        by_cases hpd : d = p
        · simp [hpd]
        · have := hD p (by omega)
          simp [hpd, this]
      · have hk := hB k
        rw [levelOf_snoc, levelOf_snoc, List.flatMap_append, List.map_append,
          hf _ fun i hi => lt_of_mem_levelOf hi, hp _ fun i hi => lt_of_mem_levelOf hi]
        by_cases hkd : d = k
        · subst hkd
          have hz := o3 d (Nat.le_refl d)
          rw [hz, List.replicate_zero, List.append_nil] at hk
          have hne : ¬d = d + 1 := by omega
          simp only [↓reduceIte, hne, List.append_nil, List.map_nil, List.flatMap_cons, List.flatMap_nil, hn, o1, hk,
            List.getLast?_concat]
        · by_cases hk1 : d = k + 1
          · subst hk1
            obtain ⟨g1, g2⟩ := o5 k rfl
            have hpl := parentOf_last xs (k + 1, a)
            simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hpl
            obtain ⟨m, hm⟩ : ∃ m, st.reverse.getD k 0 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos g1).symm⟩
            rw [hm] at hk g2
            rw [g2, hk]
            simp only [hkd, ↓reduceIte, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, hpl,
              List.append_assoc, List.singleton_append, List.replicate_succ, Nat.add_sub_cancel]
          · have e : st2.reverse.getD k 0 = st.reverse.getD k 0 := by
              by_cases hlt : k + 1 < d
              · exact o4 k hlt
              · rw [o2 k (by omega), o3 k (by omega)]
            simp only [hkd, hk1, ↓reduceIte, List.append_nil, List.map_nil, List.flatMap_nil, e, hk]

/-- **The children of a level** (architecture §8.7.1): in a forest whose depths are right, the parents of level `k + 1`
in order are level `k`'s nodes in order, each repeated its arity's times; so the children of level `k`'s `j`-th node are
level `k + 1`'s positions from the sum of the arities before it, as many as its arity. -/
theorem levels_parents {xs : List (Nat × Nat)} (h : DepthForest xs) (k : Nat) :
    (levelOf xs (k + 1)).map (parentOf xs) =
      (levelOf xs k).flatMap fun i => List.replicate (xs.getD i (0, 0)).2 (some i) := by
  obtain ⟨st, hr, hs⟩ := h
  rw [(depthRun_levels xs st hr).2 k]
  have : st.reverse.getD k 0 = 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : st.reverse[k]? with
    | none => rfl
    | some v => exact sum_zero_iff.1 hs v (List.mem_reverse.1 (List.mem_of_getElem? e))
  rw [this, List.replicate_zero, List.append_nil]

/-- No level is skipped: an empty level has none below it. -/
theorem levelOf_gap {xs : List (Nat × Nat)} (h : DepthForest xs) {k : Nat} (hk : levelOf xs k = []) :
    levelOf xs (k + 1) = [] := by
  have := levels_parents h k
  rw [hk, List.flatMap_nil] at this
  exact List.map_eq_nil_iff.1 this

/-- A scan on a stack owing nothing reads as from the empty stack. -/
theorem depthStep_zero {st : List Nat} (h : st.sum = 0) (x : Nat × Nat) : depthStep st x = depthStep [] x := by
  have : st.dropWhile (· == 0) = [] := by
    induction st with
    | nil => rfl
    | cons v st ih =>
      have hv : v = 0 := by simp at h; omega
      subst hv; simp only [List.dropWhile_cons, beq_self_eq_true, if_true]; exact ih (by simpa using h)
  unfold depthStep; simp only [this]; rfl

theorem DepthForest.append {xs ys : List (Nat × Nat)} (hx : DepthForest xs) (hy : DepthForest ys) :
    DepthForest (xs ++ ys) := by
  obtain ⟨s, hs, hs0⟩ := hx
  obtain ⟨t, ht, ht0⟩ := hy
  rw [DepthForest, depthRun_append, hs, Option.bind_some]
  cases ys with
  | nil => exact ⟨s, rfl, hs0⟩
  | cons y ys =>
    refine ⟨t, ?_, ht0⟩
    simp only [depthRun] at ht ⊢
    rw [depthStep_zero hs0]; exact ht

theorem DepthForest.flatten : ∀ cs : List (List (Nat × Nat)), (∀ c ∈ cs, DepthForest c) → DepthForest cs.flatten
  | [], _ => ⟨[], rfl, rfl⟩
  | c :: cs, h => by
    rw [List.flatten_cons]
    exact (h c (by simp)).append (DepthForest.flatten cs fun c' hc => h c' (by simp [hc]))

/-- While the scan runs, the subtrees owed (`treeNeed`) are the sum of the stack: at the end nothing is owed. -/
theorem depthRun_sum : ∀ (xs : List (Nat × Nat)) (st st' : List Nat), treeNeed Prod.snd st.sum xs = some 0 →
    depthRun st xs = some st' → st'.sum = 0
  | [], st, st', hn, hr => by
    simp only [treeNeed, Option.some.injEq] at hn
    simp only [depthRun, Option.some.injEq] at hr
    rw [← hr, hn]
  | x :: xs, st, st', hn, hr => by
    simp only [depthRun] at hr
    cases hs : depthStep st x with
    | none => simp [hs] at hr
    | some s2 =>
      rw [hs, Option.bind_some] at hr
      have hsum := dropZ_sum st
      have hne := dropZ_head st
      unfold depthStep at hs
      simp only at hs
      split at hs
      · simp only [Option.some.injEq] at hs
        subst hs
        generalize st.dropWhile (· == 0) = S at hsum hne hr
        rcases S with _ | ⟨t, r⟩
        · simp only [List.sum_nil] at hsum; rw [← hsum] at hn; simp [treeNeed] at hn
        · have ht := hne t r rfl
          simp only [List.sum_cons] at hsum
          obtain ⟨k, hk⟩ : ∃ k, st.sum = k + 1 := ⟨st.sum - 1, by omega⟩
          rw [hk, treeNeed] at hn
          refine depthRun_sum xs (x.2 :: (t - 1) :: r) st' ?_ hr
          show treeNeed Prod.snd (x.2 + (t - 1 + r.sum)) xs = some 0
          rwa [show x.2 + (t - 1 + r.sum) = k + x.2 by omega]
      · simp at hs

/-- One tree whose scan passes is a `DepthForest`. -/
theorem DepthForest.of_tree {xs : List (Nat × Nat)} (ht : TreeOK Prod.snd xs) {st : List Nat}
    (hr : depthRun [] xs = some st) : DepthForest xs := by
  refine ⟨st, hr, ?_⟩
  match xs, ht, hr with
  | [], ht, _ => simp [TreeOK, treeNeed] at ht
  | x :: xs, ht, hr =>
    simp only [depthRun] at hr
    cases hs : depthStep [] x with
    | none => simp [hs] at hr
    | some s2 =>
      rw [hs, Option.bind_some] at hr
      have e : s2 = [x.2] := by simp [depthStep] at hs; exact hs.2.symm
      subst e
      exact depthRun_sum xs [x.2] st (by simpa [TreeOK, treeNeed] using ht) hr

/-- The `(depth, arity)` rows `depthBadAt` reads from the payload rows `l` starting at row `j`: depth `ds[i] - base`. -/
def depthRows {α : Type} (ar : α → Nat) (ds : Array Int) (base : Int) (l : List α) (j : Nat) : List (Nat × Nat) :=
  (l.zipIdx j).map fun p => (((ds[p.2]?.getD 0) - base).toNat, ar p.1)

/-- The rows' arities are the payload's: `treeNeed` reads the same counts. -/
theorem treeNeed_depthRows {α : Type} (ar : α → Nat) (ds : Array Int) (base : Int) :
    ∀ (l : List α) (j k : Nat), treeNeed Prod.snd k (depthRows ar ds base l j) = treeNeed ar k l
  | [], _, k => by simp [depthRows, treeNeed]
  | a :: l, j, 0 => by simp [depthRows, treeNeed]
  | a :: l, j, k + 1 => by
    have := treeNeed_depthRows ar ds base l (j + 1) (k + ar a)
    simp only [depthRows] at this ⊢
    simpa [treeNeed] using this

/-- **`depthBadAt` that finds no node**: its scan from `st` over the `fuel` payload rows from `j` passes. -/
theorem depthBadAt_none {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (base : Int) :
    ∀ fuel j st, depthBadAt ar rs ds base fuel j st = none →
      ∃ st', depthRun st (depthRows ar ds base ((rs.toList.drop j).take fuel) j) = some st'
  | 0, _, st, _ => ⟨st, by simp [depthRows, depthRun]⟩
  | fuel + 1, j, st, h => by
    by_cases hj : j < rs.size
    · rw [List.drop_eq_getElem_cons (by simpa using hj)]
      simp only [depthBadAt, hj, ↓reduceDIte] at h
      split at h
      · rename_i he
        obtain ⟨st', h'⟩ := depthBadAt_none ar rs ds base fuel (j + 1) _ h
        refine ⟨st', ?_⟩
        simp only [depthRows, List.take_succ_cons, List.zipIdx_cons, List.map_cons, depthRun, Array.getElem_toList]
        simp only [depthRows] at h'
        have hs : depthStep st (((ds[j]?.getD 0) - base).toNat, ar rs[j]) =
            some (ar rs[j] :: match st.dropWhile (· == 0) with | [] => [] | k :: r => (k - 1) :: r) := by
          simp only [depthStep, beq_iff_eq] at he ⊢
          rw [if_pos (by omega)]
        rw [hs, Option.bind_some]
        exact h'
      · cases h
    · rw [List.drop_eq_nil_of_le (by simp; omega)]
      exact ⟨st, by simp [depthRows, depthRun]⟩

theorem dropZ_len : ∀ st : List Nat, (st.dropWhile (· == 0)).length ≤ st.length
  | [] => by simp
  | a :: t => by simp only [List.dropWhile_cons]; split <;> simp <;> have := dropZ_len t <;> omega

/-- **`depthBadAt` that finds no node reads depths as nonnegative counts**: row `i` of the scanned span has
`ds[i] - base = D` for a natural `D`, at most the stack's length plus the rows passed since `j`. -/
theorem depthBadAt_nonneg {α : Type} (ar : α → Nat) (rs : Array α) (ds : Array Int) (base : Int) :
    ∀ fuel j st, depthBadAt ar rs ds base fuel j st = none → ∀ i, j ≤ i → i < j + fuel → i < rs.size →
      ∃ D : Nat, (ds[i]?.getD 0) - base = D ∧ D ≤ st.length + (i - j)
  | 0, j, st, _, i, h1, h2, _ => by omega
  | fuel + 1, j, st, h, i, h1, h2, h3 => by
    have hj : j < rs.size := by omega
    simp only [depthBadAt, hj, ↓reduceDIte] at h
    have hl := dropZ_len st
    by_cases he : (ds[j]?.getD 0 - base == ((st.dropWhile (· == 0)).length : Int)) = true
    · simp only [he, if_true] at h
      simp only [beq_iff_eq] at he
      by_cases hij : i = j
      · subst hij; exact ⟨_, he, by omega⟩
      · obtain ⟨D, hD, hD2⟩ := depthBadAt_nonneg ar rs ds base fuel (j + 1) _ h i (by omega) (by omega) h3
        refine ⟨D, hD, ?_⟩
        rcases hS : st.dropWhile (· == 0) with _ | ⟨k, r⟩
          <;> simp only [hS, List.length_cons, List.length_nil] at hD2 hl <;> omega
    · simp only [he] at h; cases h

/-- **A cell `treeCheck` passes is a `DepthForest`**: one tree (`treeBad_none`) whose depths `depthBadAt` finds right. -/
theorem DepthForest.of_cell {α : Type} {ar : α → Nat} {rs : Array α} {ds : Array Int} {base : Int} {fuel j : Nat}
    (ht : TreeOK ar ((rs.toList.drop j).take fuel)) (h : depthBadAt ar rs ds base fuel j [] = none) :
    DepthForest (depthRows ar ds base ((rs.toList.drop j).take fuel) j) :=
  let ⟨_, hr⟩ := depthBadAt_none ar rs ds base fuel j [] h
  DepthForest.of_tree (by unfold TreeOK; rw [treeNeed_depthRows]; exact ht) hr

/-- The `c` children of `C` from child `a` on, in child order: row `a + j`, `B.dflt` past the last. -/
noncomputable def Vals.rowsAt {B : Obj} {k : USize} (C : Vals B k) (a c : Nat) : List B.El :=
  (List.range c).map fun j => if h : a + j < k.toNat then ValsB.row C ⟨a + j, h⟩ else B.dflt

theorem Vals.rowsAt_add {B : Obj} {k : USize} (C : Vals B k) (a c d : Nat) :
    Vals.rowsAt C a (c + d) = Vals.rowsAt C a c ++ Vals.rowsAt C (a + c) d := by
  simp only [Vals.rowsAt, List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro j _; simp [Nat.add_assoc]

-- A named proof, not an inline `by simp`: in this exposed module an inline proof is inlined, and `rw` of the start index
-- then fails (motive is not type correct) where the lemma's argument is rewritten with it.
theorem Vals.rowsAt_length {B : Obj} {k : USize} (C : Vals B k) (a c : Nat) : (Vals.rowsAt C a c).length = c := by
  simp [Vals.rowsAt]

/-- **Row `i` of `rollGo`** where `P i` and row `i`'s children `ix[i], …` lie below `k`: the shape row with its `X` places
filled by those children of `C` (`Bt` is `C` and one null row; the sum case reads `k` for the summand not taken). -/
theorem Lang.PF.rollGo_row {B : Obj} {k : USize} (C : Vals B k) (Bt : ValsB true B (k + 1))
    (wB : ValsB.WFOn Bt fun j => j.1 < k.toNat)
    (rB : ∀ (j : Fin (k + 1).toNat) (hj : j.1 < k.toNat), ValsB.row Bt j = ValsB.row C ⟨j.1, hj⟩)
    (h63 : k.toNat < 2 ^ 63) :
    {o b : Bool} → (G : Lang.PF Obj b) → {n : USize} → (ix : Enc) → (S : Lang.PF.Cols o G n) →
    {R : ValsB o (G.app fun _ => B) n} → Lang.PF.rollGo C Bt G ix S = .ok R → (P : Fin n.toNat → Prop) →
    (∀ i, P i → ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + G.Sh.2 (Lang.PF.row S i) ≤ k.toNat) →
    ∀ i, P i → ValsB.row R i = G.toEl (G.join (Lang.PF.row S i)
      (Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat (G.Sh.2 (Lang.PF.row S i)))
      (Vals.rowsAt_length C _ _))
  | _, _, .one, _, _, _, _, h, _, _, _, _ => by
    simp only [Lang.PF.rollGo, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | _, _, .const _, _, _, _, _, h, _, _, _, _ => by
    simp only [Lang.PF.rollGo, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | false, _, .X _, n, ix, _, R, h, P, hP, i, hi => by
    simp only [Lang.PF.rollGo] at h
    obtain ⟨j, e, r⟩ := ValsB.gather_row C h i
    have hj : j.1 < k.toNat := by have := hP i hi; omega
    have hc : Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat 1 = [ValsB.row C j] := by
      simp [Vals.rowsAt, e, hj]
    rw [r]; simp only [hc]; rfl
  | true, _, .X _, n, ix, _, R, h, P, hP, i, hi => by
    simp only [Lang.PF.rollGo] at h
    obtain ⟨j, e, r⟩ := ValsB.gather_row Bt h i
    have hj : j.1 < k.toNat := by have := hP i hi; dsimp only at this; omega
    have hc : Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat 1 = [ValsB.row C ⟨j.1, hj⟩] := by
      simp [Vals.rowsAt, e, hj]
    rw [r, rB j hj]; simp only [hc]; rfl
  | _, _, .prod f g _, n, ix, x, R, h, P, hP, i, hi => by
    simp only [Lang.PF.rollGo, bind, Except.bind_eq_ok', pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨c, hc, a, ha, kk, hkk, ix₂, hix₂, r₁, h₁, r₂, h₂, h⟩ := h
    subst h
    obtain ⟨-, rc⟩ := Lang.PF.nX_spec x.1 hc
    obtain ⟨-, rk⟩ := colConst_get hkk
    obtain ⟨-, -, -, ra⟩ := colMap_raw ha
    obtain ⟨-, -, -, rm⟩ := colMap_raw hix₂ (hF := Or.inr (nulFree₂ (colMap_closed (by lockstep) ha).2.2
      (colConst_plain hkk).2))
    -- below `k`, the `min` with `k` keeps `ix + nX`: row `i`'s second factor starts after the first's children
    have hw₂ : ∀ i, P i → ((Enc.raw .i64 n ix₂)[i.1]?.getD 0).toNat =
        ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + f.Sh.2 (Lang.PF.row x.1 i) := fun i hi => by
      have hp := hP i hi
      simp only [Lang.PF.row] at hp
      have ea := ra i.1 i.2
      simp only [Op.eval, Except.ok.injEq, rc i] at ea
      have hs : ((Enc.raw .i64 n a)[i.1]?.getD 0).toNat =
          ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + f.Sh.2 (Lang.PF.row x.1 i) := by
        have e : ∀ m : Nat, (UInt64.ofNat m).toNat = m % 2 ^ 64 := fun m => by simp
        rw [← ea, UInt64.toNat_add, e]; omega
      have em := rm i.1 i.2
      rw [rk i.1 i.2, Op.eval_min (by omega) (by rw [USize.toNat_toUInt64]; omega)] at em
      rw [← Except.ok.inj em, if_neg (by rw [USize.toNat_toUInt64]; omega), hs]
    have i1 := Lang.PF.rollGo_row C Bt wB rB h63 f ix x.1 h₁ P (fun i hi => by
      have := hP i hi; simp only [Lang.PF.row] at this; omega) i hi
    have i2 := Lang.PF.rollGo_row C Bt wB rB h63 g ix₂ x.2 h₂ P (fun i hi => by
      have := hP i hi; simp only [Lang.PF.row] at this; rw [hw₂ i hi]; omega) i hi
    rw [hw₂ i hi] at i2
    have l1 := Vals.rowsAt_add C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat (f.Sh.2 (Lang.PF.row x.1 i))
      (g.Sh.2 (Lang.PF.row x.2 i))
    have hl : (Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat (f.Sh.2 (Lang.PF.row x.1 i))).length =
        f.Sh.2 (Lang.PF.row x.1 i) := Vals.rowsAt_length C _ _
    simp only [ValsB.row, i1, i2, Lang.PF.row, Lang.PF.join, Lang.PF.toEl, l1, List.take_left' hl,
      List.drop_left' hl]
  | _, _, .sum f g _, n, ix, s, R, h, P, hP, i, hi => by
    rcases hv : scView _ s with ⟨hh, x⟩ | ⟨hh, tag, x, y⟩
    · -- a band at `F(1)`: `f` is `1`, `g` the atom, and the column is read as it is
      have k : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
        fun _ p => by cases p; rfl
      simp only [Lang.PF.rollGo, hv] at h
      obtain ⟨hf, hg⟩ := Obj.band_some hh
      cases g with
      | const A =>
        simp only [Lang.PF.app] at hg; subst hg
        cases f with
        | X => simp [Lang.PF.isX, bind, Except.bind] at h
        | one =>
          simp only [Lang.PF.isX, Bool.false_eq_true, if_false, pure, Except.pure, bind, Except.bind] at h
          split at h
          · split at h
            · rename_i ht; subst ht; cases h
              have hr : Lang.PF.row s i = Lang.PF.optEl _ _ hh (x.get i) := by
                simp only [Lang.PF.row]; rw [hv]; rfl
              obtain hx | ⟨u, hx⟩ : x.get i = Option.none ∨ ∃ u, x.get i = some u := by
                cases x.get i <;> simp
              · have hr' : Lang.PF.row s i = .inl () := by rw [hr, hx]; simp [Lang.PF.optEl, k]
                simp only [hr']
                simp [ValsB.row, sumRowOf, hx, Obj.optEl, k, Lang.PF.join, Lang.PF.toEl]
              · have hr' : Lang.PF.row s i = .inr u := by rw [hr, hx]; simp [Lang.PF.optEl, k]
                simp only [hr']
                simp [ValsB.row, sumRowOf, hx, Obj.optEl, k, Lang.PF.join, Lang.PF.toEl]
            · cases h
          · cases h
        | const B =>
          simp only [Lang.PF.app] at hf; subst hf
          simp only [Lang.PF.isX, Bool.false_eq_true, if_false, pure, Except.pure, bind, Except.bind] at h
          split at h
          · split at h
            · rename_i ht; subst ht; cases h
              have hr : Lang.PF.row s i = Lang.PF.optEl _ _ hh (x.get i) := by
                simp only [Lang.PF.row]; rw [hv]; rfl
              obtain hx | ⟨u, hx⟩ : x.get i = Option.none ∨ ∃ u, x.get i = some u := by
                cases x.get i <;> simp
              · have hr' : Lang.PF.row s i = .inl () := by rw [hr, hx]; simp [Lang.PF.optEl, k]
                simp only [hr']
                simp [ValsB.row, sumRowOf, hx, Obj.optEl, k, Lang.PF.join, Lang.PF.toEl]
              · have hr' : Lang.PF.row s i = .inr u := by rw [hr, hx]; simp [Lang.PF.optEl, k]
                simp only [hr']
                simp [ValsB.row, sumRowOf, hx, Obj.optEl, k, Lang.PF.join, Lang.PF.toEl]
            · cases h
          · cases h
        | sum _ _ _ => exact nomatch hf
        | prod _ _ _ => exact nomatch hf
      | one => exact nomatch hg
      | X => exact nomatch hg
      | sum _ _ _ => exact nomatch hg
      | prod _ _ _ => exact nomatch hg
    · simp only [Lang.PF.rollGo, hv, bind, Except.bind_eq_ok'] at h
      obtain ⟨kk, hkk, d, hd, td, htd, a₁, ha₁, r₁, h₁, a₂, ha₂, r₂, h₂, h⟩ := h
      obtain ⟨-, rk⟩ := colConst_get hkk
      obtain ⟨-, -, -, rd⟩ := colMap_raw hd
      obtain ⟨-, -, -, rt⟩ := colMap_raw htd
      obtain ⟨-, -, -, r1⟩ := colMap_raw ha₁
      obtain ⟨-, -, -, r2⟩ := colMap_raw ha₂
      -- `ix + tag·(k - ix)` and `k - tag·(k - ix)`: the summand the tag names reads at `ix`, the other at `k`
      have hw : ∀ j : Fin n.toNat, (Enc.raw .i64 n a₁)[j.1]?.getD 0 =
          (if tag.get j then k.toUInt64 else (Enc.raw .i64 n ix)[j.1]?.getD 0) ∧
          (Enc.raw .i64 n a₂)[j.1]?.getD 0 = (if tag.get j then (Enc.raw .i64 n ix)[j.1]?.getD 0 else k.toUInt64) := by
        -- `k - (k - w) = w` read as `(w + (k - w)) - (k - w)`, from the two cancellations both directions have
        have u : ∀ K W : UInt64, K - (K - W) = W := fun K W => by
          have e : W + (K - W) = K := by rw [UInt64.add_comm, UInt64.sub_add_cancel]
          calc K - (K - W) = (W + (K - W)) - (K - W) := by rw [e]
            _ = W := UInt64.add_sub_cancel _ _
        intro j
        obtain ⟨b, hb, eb⟩ := Arr.get_u1 tag j
        have e1 := rd j.1 j.2
        have e2 := rt j.1 j.2
        have e3 := r1 j.1 j.2
        have e4 := r2 j.1 j.2
        simp only [Op.eval, Except.ok.injEq, rk j.1 j.2, hb, Option.getD_some, eb] at e1 e2 e3 e4
        rw [← e3, ← e4, ← e2, ← e1]
        cases tag.get j <;> simp only [if_true, if_false, Bool.false_eq_true, UInt64.mul_one, UInt64.mul_zero,
          UInt64.add_zero, UInt64.sub_zero, and_true] <;>
          exact ⟨by rw [UInt64.add_comm, UInt64.sub_add_cancel], u _ _⟩
      have hr : ∀ j, Lang.PF.row s j = if tag.get j then .inr (Lang.PF.row y j) else .inl (Lang.PF.row x j) := by
        intro j; simp only [Lang.PF.row, hv, sumRowOf]
      have hp := hP i hi
      rw [hr i] at hp
      obtain ⟨e1, e2⟩ := hw i
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        simp only [ValsB.row, ValsB.view_ofGen, sumRowOf]
        by_cases ht' : tag.get i = true
        · have ht : tag.get i = true := ht'
          have hri : Lang.PF.row s i = .inr (Lang.PF.row y i) := by rw [hr i, if_pos ht]
          simp only [ht, if_true, hri] at hp e2 ⊢
          have i2 := Lang.PF.rollGo_row C Bt wB rB h63 g a₂ y h₂ (fun j => P j ∧ tag.get j = true)
            (fun j ⟨hj, htj⟩ => by
              have := hP j hj; rw [hr j, htj] at this; rw [(hw j).2, htj]; simpa using this) i ⟨hi, ht⟩
          rw [e2] at i2
          simp only [i2, Lang.PF.join, Lang.PF.toEl] <;> rfl
        · have ht : tag.get i = false := by simpa using ht'
          have hri : Lang.PF.row s i = .inl (Lang.PF.row x i) := by rw [hr i, if_neg ht']
          simp only [ht, Bool.false_eq_true, if_false, hri] at hp e1 ⊢
          have i1 := Lang.PF.rollGo_row C Bt wB rB h63 f a₁ x h₁ (fun j => P j ∧ tag.get j = false)
            (fun j ⟨hj, htj⟩ => by
              have := hP j hj; rw [hr j, htj] at this; rw [(hw j).1, htj]; simpa using this) i ⟨hi, ht⟩
          rw [e1] at i1
          simp only [i1, Lang.PF.join, Lang.PF.toEl] <;> rfl
      · -- none at `F(1)` but a band at `F(B)`: `g = X`, `B = t`, `f` a unit; the column is the gathered children
        rename_i t hB
        have k' : ∀ {a b : Prop} {α : Type} (c : α) (p : a ∧ b), @And.rec a b (fun _ => α) (fun _ _ => c) p = c :=
          fun _ p => by cases p; rfl
        obtain ⟨hf1, hg1⟩ := Obj.band_some hB
        have hgen : t ≠ .general := by
          rintro rfl; rw [hf1, hg1] at hB; simp [Obj.band, QAtomicType.width] at hB
        cases g with
        | X =>
          simp only [Lang.PF.app] at hg1; subst hg1
          -- `f` is a unit: `1` or `const 1`; `X`, sums and products have no `.one` value at `F(B)`
          cases f <;> try (simp [Lang.PF.app] at hf1; done)
          all_goals try (simp only [Lang.PF.app] at hf1; subst hf1)
          all_goals
            split at h
            · rename_i b hab
              simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
              dsimp only [Lang.PF.app, ValsB.asOpt] at hab
              simp at hab
              subst hab
              simp only [Lang.PF.rollGo, ValsB.gather, ColB.gather] at h₂
              obtain ⟨j, ej, rj⟩ := Opt.gather_row Bt h₂ i
              simp only [ValsB.row, ValsB.view_ofOpt, sumRowOf, rj]
              simp only [ValsB.WFOn, ColB.OwnedOn] at wB
              by_cases ht' : tag.get i = true
              · -- the tag names the child: row `ix[i] < k` of `Bt`, owned, so `C`'s row
                have hri : Lang.PF.row s i = .inr () := by rw [hr i, if_pos ht']
                rw [if_pos ht'] at e2
                have hp' : ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat + 1 ≤ k.toNat := by
                  simpa [if_pos ht'] using hp
                have ej' : ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat = j.1 := by rw [← e2]; exact ej
                have hj : j.1 < k.toNat := by omega
                obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp ((wB j).1 hj)
                have hrow := rB j hj
                simp only [ValsB.row, ColB.get, hu, Option.getD_some] at hrow
                have hc : Vals.rowsAt C ((Enc.raw .i64 n ix)[i.1]?.getD 0).toNat 1 =
                    [ValsB.row C ⟨j.1, hj⟩] := by simp [Vals.rowsAt, ej', hj]
                rw [hu]; simp only [hri]
                simp only [Sum.elim_inr, hc]
                simp [Obj.optEl, k', Lang.PF.join, Lang.PF.toEl, hrow]
              · -- the tag names the unit: row `k` of `Bt`, the appended null
                have hri : Lang.PF.row s i = .inl (Lang.PF.row x i) := by rw [hr i, if_neg ht']
                rw [if_neg ht'] at e2
                have hj : ¬ j.1 < k.toNat := by rw [← ej, e2, USize.toNat_toUInt64]; omega
                have hnull := (wB j).2 hj
                rw [Opt.filler_ne hgen] at hnull
                rw [hnull]; simp only [hri]
                simp [Obj.optEl, k', Lang.PF.join, Lang.PF.toEl]
            · simp [throw, throwThe, MonadExceptOf.throw] at h
        | const A =>
          simp only [Lang.PF.app] at hg1; subst hg1
          exfalso
          cases f with
          | X => simp only [Lang.PF.app] at hf1 hh hB; subst hf1; rw [hh] at hB; cases hB
          | one => simp only [Lang.PF.app] at hh hB; rw [hh] at hB; cases hB
          | const A => simp only [Lang.PF.app] at hf1 hh hB; subst hf1; rw [hh] at hB; cases hB
          | sum _ _ _ => simp [Lang.PF.app] at hf1
          | prod _ _ _ => simp [Lang.PF.app] at hf1
        | one => simp [Lang.PF.app] at hg1
        | sum _ _ _ => simp [Lang.PF.app] at hg1
        | prod _ _ _ => simp [Lang.PF.app] at hg1

/-- **Row `i` of `rollF S C`** is shape row `i` with its `X` places filled by the children from the prefix sum of the
counts below it on: `rollF` inverts `unroll` row by row. -/
theorem Tab.rollF_row {B : Obj} {b : Bool} {F : Lang.PF Obj b} {n k : USize} (S : Lang.PF.Cols false F n)
    (C : Vals B k) (R : Vals (F.app fun _ => B) n) (h : Tab.rollF S C = .ok R) (hC : Vals.WF C)
    (hs : ((List.range n.toNat).map (Lang.PF.cntAt S)).sum < 2 ^ 63) (h64 : System.Platform.numBits = 64)
    (i : Fin n.toNat) :
    ValsB.row R i = F.toEl (F.join (Lang.PF.row S i)
      (Vals.rowsAt C ((List.range i.1).map (Lang.PF.cntAt S)).sum (F.Sh.2 (Lang.PF.row S i)))
      (Vals.rowsAt_length C _ _)) := by
  obtain ⟨ix, Bt, hR, hix, hT, wB, rB⟩ := Tab.rollF_unfold S C R h hC hs h64
  have hle : ∀ m ≤ n.toNat, ((List.range m).map (Lang.PF.cntAt S)).sum ≤ k.toNat := fun m hm => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    rw [← hT, hd, List.range_add, List.map_append]; simp
  have hp : ∀ j : Fin n.toNat,
      ((List.range j.1).map (Lang.PF.cntAt S)).sum + F.Sh.2 (Lang.PF.row S j) ≤ k.toNat := fun j => by
    have := hle (j.1 + 1) j.2
    rw [List.range_succ, List.map_append] at this
    simpa [Lang.PF.cntAt, dif_pos j.2] using this
  have e0 : ∀ m : Nat, (UInt64.ofNat m).toNat = m % 2 ^ 64 := fun m => by simp
  have e : ∀ j : Fin n.toNat,
      ((Enc.raw .i64 n ix)[j.1]?.getD 0).toNat = ((List.range j.1).map (Lang.PF.cntAt S)).sum := fun j => by
    rw [hix j]; show (UInt64.ofNat _).toNat = _
    have := hle j.1 (Nat.le_of_lt j.2)
    rw [e0, Nat.mod_eq_of_lt (by omega)]
  have := Lang.PF.rollGo_row C Bt wB rB (by omega) F ix S hR (fun _ => True)
    (fun j _ => by rw [e j]; exact hp j) i trivial
  rw [e i] at this; exact this

end Rel
