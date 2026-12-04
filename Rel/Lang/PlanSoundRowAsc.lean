module

public import Rel.Lang.PlanSoundRowFused
public import Rel.Lang.PlanSoundRowNative

@[expose] public section

/-! # `RowSound` of `asc`: `ascB` on its relation's whole table (`GenK.ofRel`) -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- The key `ascB` writes: the `pos` encoding, where `Tab.asc` materialises `Arr.pos`. -/
def posArr (n : USize) : Arr .i64 n := ⟨.pos, trivial, rfl⟩

/-- **`ascB` builds `Tab.asc`**, its key held as `posArr` (`posB` stores nothing). -/
theorem ascB_builds (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) {B : Obj} {Pv : Tab B B} {U : Tab .long B} {P : TabB}
    {fg : Array Fun × Array Fun} {rs : Array Val} {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hasc : Tab.asc Pv = .ok U) (hPk : ColsOf B P.key) (hP : TabHolds P Pv rs) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (W : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf .long W.key → ColsOf B W.val →
      TabHolds W (⟨U.n, posArr U.n, U.val⟩ : Tab .long B) (rs ++ ys) →
      ∃ fg', Builds abiOf I fg2 fg' (kk W) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (ascB B P >>= kk) rs out := by
  unfold Tab.asc at hasc
  cases hbad : B.ascBad
  case some => rw [hbad] at hasc; cases hasc
  rw [hbad] at hasc
  dsimp only at hasc
  obtain ⟨z, hz, hasc⟩ := GenK.bind_ok hasc
  obtain ⟨U0, hU0, hasc⟩ := GenK.bind_ok hasc
  obtain ⟨p, -, hasc⟩ := GenK.bind_ok hasc
  obtain rfl := Except.ok.inj hasc
  have e1 : P.regs = P.n :: (Cols.regs P.key ++ Cols.regs P.val) := by simp [TabB.regs, Cols.regs_append]
  unfold TabHolds tabVals at hP
  rw [e1] at hP
  obtain ⟨hn, hkv⟩ := mapM_get_cons hP
  obtain ⟨hk, -⟩ := mapM_split (ColsOf.regs_length hPk Pv.key) hkv
  unfold ascB
  rw [hbad]
  simp only [pure_bind, bind_assoc]
  refine Builds.bind1E (Free.wordsB _ _) (wordsB_builds hn (by rw [← colConst_eq]; exact colConst_zeros hz))
    fun cr xs0 hcr => ?_
  have hE0 : Extends rs (rs ++ xs0) := fun h => get_app h
  have hlong : ColsOf .long [Col.atom "" .i64 cr] := ⟨"", cr, rfl⟩
  obtain ⟨zc, hzc, hsc⟩ := canOK_total (⟨Pv.n, z, Pv.key⟩ : Tab .long B)
  refine canonT_builds (a := .long) (b := B) (R := (⟨Pv.n, z, Pv.key⟩ : Tab .long B)) (R' := U0)
    (T := ⟨P.n, [.atom "" .i64 cr], P.key⟩) h63 hlong hPk ?_ hU0 hzc hsc hfo ?_
  · simp only [TabB.regs, Cols.regs_append, Cols.regs, Col.regs, List.append_nil]
    refine omapM_cons.mpr ⟨_, _, hE0 hn, ?_, rfl⟩
    exact omapM_cons.mpr ⟨_, _, hcr, mapM_extends hE0 hk, rfl⟩
  intro fg2 W ys he hf ho hs1 hs2 hrW
  have wk : ColsOf .long W.key := ColsOf.shape _ hlong hs1
  have wv : ColsOf B W.val := ColsOf.shape _ hPk hs2
  refine Builds.bind1E Free.posB posB_builds fun pc xs1 hpc => ?_
  have hE1 : Extends (rs ++ xs0 ++ ys) (rs ++ xs0 ++ ys ++ xs1) := fun h => get_app h
  have e2 : W.regs = W.n :: (Cols.regs W.key ++ Cols.regs W.val) := by simp [TabB.regs, Cols.regs_append]
  rw [e2] at hrW
  obtain ⟨hn2, hkv2⟩ := mapM_get_cons hrW
  obtain ⟨-, hv2⟩ := mapM_split (ColsOf.regs_length wk U0.key) hkv2
  have ea : rs ++ xs0 ++ ys ++ xs1 = rs ++ (xs0 ++ ys ++ xs1) := by simp [Array.append_assoc]
  rw [ea]
  refine hkk fg2 _ _ he hf ho ⟨"", pc, rfl⟩ wv ?_
  rw [← ea]
  unfold TabHolds tabVals
  simp only [TabB.regs, Cols.regs_append, Cols.regs, Col.regs, List.append_nil]
  refine omapM_cons.mpr ⟨_, _, hE1 hn2, ?_, rfl⟩
  exact omapM_cons.mpr ⟨_, _, hpc, mapM_extends hE1 hv2, rfl⟩

theorem rowSound_asc {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.asc, l))
    (h63 : (2 ^ 63 : USize).toNat = 2 ^ 63) : RowSound r := by
  intro A B xs hxs
  have gr := argB_asc_grows (A := A) (B := B) hl xs hxs
  by_cases h : ∃ (x : Tm B B), A = .long ∧ xs = [⟨B, B, x⟩]
  case neg =>
    refine ⟨gr, fun _ _ _ => .error "asc: not one relation on the elements", fun _ _ _ _ _ _ _ _ _ => ?_⟩
    intro K _ _ _ _ _ hU
    cases hU
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨Tx, bTx⟩ := (hxs _ (List.mem_singleton_self _)).2
  refine ⟨gr, fun dem θ _ => Tx dem θ ⟨none, none, none⟩ >>= fun Rv => Tab.asc Rv >>= fun a =>
    .ok ⟨a.n, posArr a.n, a.val⟩, ?_⟩
  intro Γ hs σ ω ρ θ R0 hg hσ K hok _ hB _ u hu
  have bx : BldSound Γ R0 (PlanOk σ ω · x) (fun D => tabB σ D x) (x.den ρ) (Tx σ.dem θ) :=
    bTx Γ (((Tm.slotsOk_args _ _).1 hs).2 _ (List.mem_singleton_self _)) σ ω ρ θ R0 hg hσ
  rw [planOk_args σ _ _ (List.cons_ne_nil _ _), List.map_cons, List.map_nil, SpineOk] at hok
  obtain ⟨hr, -, hx⟩ := hok
  have hrs : rowShapes r K.shape = [.none] := by
    unfold rowShapes; rw [hl]; simp
  have hox : PlanOk σ ω (Rel.Known.shape (A := B) (B := B) ⟨none, none, none⟩) x :=
    hx _ (List.mem_singleton_self _) _ (by rw [hrs, List.mem_singleton]; rfl)
  have hsym : r.sym = "asc" := by
    have := kernRows_mem hl
    simp [kernRows, List.mem_map, List.mem_append] at this
    grind
  have hrow : r = ascRow := by
    have e : prims.filter (fun p => p.sym == "asc") = [ascRow] := rfl
    have : r ∈ prims.filter (fun p => p.sym == "asc") := List.mem_filter.2 ⟨hr, by simp [hsym]⟩
    rw [e] at this
    exact List.mem_singleton.1 this
  obtain ⟨Rv, hRv, hu⟩ := GenK.bind_ok hu
  obtain ⟨a, ha, hu⟩ := GenK.bind_ok hu
  obtain rfl := Except.ok.inj hu
  have kE : (⟨none, none, none⟩ : Known B B).WF := ⟨trivial, trivial, trivial⟩
  obtain ⟨wR, rR, bR⟩ := bx (K := ⟨none, none, none⟩) hox hB hB kE Rv hRv
  have wa := Tab.asc_wf ha wR
  have erow : ∀ (i : Fin a.n.toNat), Arr.get (posArr a.n) i = Arr.get (a.key : Arr .i64 a.n) i := by
    intro i
    have : ∃ p, Arr.pos a.n = .ok p ∧ (a.key : Arr .i64 a.n) = p := by
      have h' := ha
      unfold Tab.asc at h'
      split at h'
      · cases h'
      obtain ⟨_, _, h'⟩ := GenK.bind_ok h'
      obtain ⟨V, _, h'⟩ := GenK.bind_ok h'
      obtain ⟨p, hp, h'⟩ := GenK.bind_ok h'
      obtain rfl := Except.ok.inj h'
      exact ⟨p, hp, rfl⟩
    obtain ⟨p, hp, e⟩ := this
    rw [e, Arr.pos_get hp, Arr.get_i64]
    show ((Enc.raw .i64 a.n .pos)[i.1]?.getD 0).toInt64 = _
    rw [raw_pos_word i.2]
  have eH : ∀ (i : (Obj.long).El) (b : B.El), (⟨a.n, posArr a.n, a.val⟩ : Tab .long B).Holds i b ↔ a.Holds i b := by
    intro i b
    refine exists_congr fun j => ?_
    show (Arr.get (posArr a.n) j = i ∧ a.val.row j = b) ↔ (Arr.get (a.key : Arr .i64 a.n) j = i ∧ a.val.row j = b)
    rw [erow j]
  refine ⟨⟨trivial, wa.2⟩, ?_, ?_⟩
  · intro i b _ _ _
    have hx' := (GenK.reps_iff _ _ _).1 rR Rv rfl
    have e : (((Tm.prim r : Tm .long B).args [⟨B, B, x⟩]).den ρ) = ascDen B fun b => ∃ c, x.den ρ b c := by
      subst hrow
      refine Eq.trans ?_ (Prim.den_ascRow (x.den ρ))
      simp [Tm.args, Tm.den, Tm.argDen]
    have ed : (fun b => ∃ c, Rv.Holds b c) = fun b => ∃ c, x.den ρ b c :=
      funext fun b => propext (exists_congr fun c => hx' b c rfl rfl trivial)
    rw [e, ← ed, ← Tab.asc_holds ha wR]
    exact eH i b
  intro D rs fg kk out hR0 _ hfo hI hkk
  have eb : argB σ D .long B (.prim r) [⟨B, B, x⟩] = (tabB σ {} x >>= ascB B) := by
    rw [argB.eq_4]; exact rowB_asc hl B D _
  show ∃ fg', Builds abiOf _ fg fg' (argB σ D _ _ (.prim r) [⟨B, B, x⟩] >>= kk) rs out
  rw [eb, bind_assoc]
  refine bR (D := {}) (rs := rs) hR0 ⟨trivial, trivial, trivial⟩ hfo hI fun fg1 W ys1 he1 hE1 ho1 w1 _ hW => ?_
  refine ascB_builds h63 ha w1 hW ho1 fun fg2 U ys2 he2 hE2 ho2 s1 s2 hU => ?_
  obtain ⟨e1', he1⟩ := he1
  obtain ⟨e2', he2⟩ := he2
  have ea : rs ++ ys1 ++ ys2 = rs ++ (ys1 ++ ys2) := by simp [Array.append_assoc]
  rw [ea]
  exact hkk fg2 U _ ⟨e1' ++ e2', by rw [he2, he1]; simp [Array.append_assoc]⟩ (hE1.trans hE2) ho2 s1 s2 (ea ▸ hU)

end Rel.Lang.Plan
