module

public import Rel.Lang.PlanSound

@[expose] public section

/-! # Q5.1: `rowB`'s fused arms (`RowSound`)

Per arm: the dispatch (`rowB` at the exact `kernRows.lookup` form), its node's `Grows`/`Typed`, then `rowSound_<op>`. -/

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-! ## `asc` (`Tab.asc`, `ascB`) -/

/-- `rowB` at a row `kernRows` sends to `Tab.asc`, at an `i64` source and one relation: `ascB` of its closed table. -/
theorem rowB_asc {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.asc, l)) (B : Obj)
    (D : Dom) (x : Dom → Bld TabB) : rowB r .long B D [x] = (x {} >>= ascB B) := by
  unfold rowB; simp only [hl]
  rw [if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.floatOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.cast) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.ymd) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.arithOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.succOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.mixOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.atRow) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.cmpOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``GenK.cmpRel) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.map) = true by simp),
    if_pos (show ((``Tab.asc : Lean.Name) == ``Tab.asc) = true by simp)]

/-- … and anywhere else it throws. -/
theorem rowB_asc_throw {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.asc, l))
    {A B : Obj} (D : Dom) (xs : List (Dom → Bld TabB)) (h : ¬ (A = .long ∧ xs.length = 1)) (st) :
    ∃ e, (rowB r A B D xs).run st = .error e := by
  unfold rowB; simp only [hl]
  rw [if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.floatOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.cast) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.ymd) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.arithOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.succOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.mixOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.atRow) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.cmpOp) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``GenK.cmpRel) = true by simp),
    if_neg (show ¬ ((``Tab.asc : Lean.Name) == ``Tab.map) = true by simp),
    if_pos (show ((``Tab.asc : Lean.Name) == ``Tab.asc) = true by simp)]
  split
  · exact absurd ⟨rfl, rfl⟩ h
  · exact ⟨_, rfl⟩

theorem Grows.ascB (B : Obj) (P : TabB) : Grows I (Plan.ascB B P) := by
  unfold Plan.ascB; split
  · exact Grows.throw _
  · simp only [pure_bind]
    refine (Grows.wordsB _ _).bind fun _ => ?_
    refine (Grows.canonT _).bind fun _ => ?_
    exact Grows.posB.bind fun _ => Grows.pure _

/-- `ascB` on a table anywhere: `wordsB` and `posB` read only `P.n` and literals, `canonT` its table as parameters. -/
theorem Typed.ascBAny {m : Nat} (B : Obj) (P : TabB) : Typed m (fun _ => True) (Plan.ascB B P) := by
  unfold Plan.ascB; split
  · exact Typed.throw _
  · simp only [pure_bind]
    refine Typed.wordsB.bind fun _ _ => ?_
    refine (Typed.canonTAny _).bind fun _ _ => ?_
    exact Typed.posB.bind fun _ _ => Typed.pure trivial

/-- **The asc arm's node grows the state and is typed** where its relation's is. -/
theorem argB_asc_grows {r : Prim} {l : List Lean.Expr} (hl : kernRows.lookup r.sym = some (``Tab.asc, l))
    {A B : Obj} (xs : List Res) (hxs : ∀ x ∈ xs, NodeSound x.2.2) (Γ : Slots)
    (hs : ((Tm.prim r : Tm A B).args xs).SlotsOk Γ) (σ : Vars) (hg : VarsGrow Γ σ) :
    (∀ D, Grows (Slots.Ok Γ) (argB σ D A B (.prim r) xs)) ∧ ∀ m D, Typed m (fun _ => True) (argB σ D A B (.prim r) xs) := by
  by_cases h : A = .long ∧ xs.length = 1
  · obtain ⟨rfl, h1⟩ := h
    obtain ⟨⟨C, E, x⟩, rfl⟩ := List.length_eq_one_iff.1 h1
    have gx := (hxs _ (List.mem_singleton_self _)).1 Γ (((Tm.slotsOk_args _ _).1 hs).2 _ (List.mem_singleton_self _)) σ hg
    have e : ∀ D, argB σ D .long B (.prim r) [⟨C, E, x⟩] = (tabB σ {} x >>= ascB B) := fun D => by
      rw [argB.eq_4]; exact rowB_asc hl B D _
    refine ⟨fun D => ?_, fun m D => ?_⟩ <;> rw [e]
    · refine Grows.bind ?_ fun P => Grows.ascB B P
      rw [tabB]; exact Grows.funT fun _ => gx.1 {}
    · exact (Typed.tabB (gx.2 m {})).bind fun P _ => Typed.ascBAny B P
  · have e : ∀ D st, ∃ e, (argB σ D A B (.prim r) xs).run st = .error e := fun D st => by
      rw [argB.eq_4]; refine rowB_asc_throw hl D _ ?_ st
      intro h'; exact h ⟨h'.1, by simpa using h'.2⟩
    refine ⟨fun D s x s' hr => ?_, fun m D is n fs gs pre x s' _ hr => ?_⟩
    · obtain ⟨_, he⟩ := e D s; rw [he] at hr; cases hr
    · obtain ⟨_, he⟩ := e D _; rw [he] at hr; cases hr

/-- **`ascB`'s zero key is `Tab.asc`'s**: `colConst n 0` (`wordsB`'s `kscatter`) answers `Arr.zeros .i64 n`'s `Enc`, both
    `wordsFoR` of `n` zero words (`colMap_enc`; `raw_scatter` for the scatter). -/
theorem colConst_zeros {n : USize} {z : Arr .i64 n} (h : Arr.zeros .i64 n = .ok z) : colConst n 0 = .ok z.enc := by
  unfold Arr.zeros colArr at h
  split at h
  · rename_i o ho
    cases h
    obtain ⟨he, -, -, hs, hw⟩ := colMap_enc ho
    obtain ⟨_, _, hc⟩ := colConst_ok n 0
    obtain ⟨hfo, -⟩ := Verify.raw_scatter 0 .pos .pos n 0 _ rfl hc
    have h8 : USize.ofNat32 8 (by decide) = 8 := USize.toNat_inj.mp (by simp)
    have hz : Enc.raw .i64 n o = Array.replicate n.toNat 0 := Array.ext (by simp [hs]) fun i h1 _ => by
      obtain ⟨_, _, _, _, -, -, -, hc', hr⟩ := hw i (by simpa [hs] using h1)
      simp [chain, Op.eval] at hc'
      simp [Array.getElem?_eq_getElem h1] at hr
      simp [hr, ← hc']
    rw [hc, hfo, colConst_raw hc]
    change _ = Except.ok o
    rw [he, hz]
    simp [wordsFoR, h8]
  · cases h

end Rel.Lang.Plan
