module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast
public import Rel.RepWFOps

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`fmap` inner block of `floatOpB` builds `Tab.keep ⟨nv, X, w⟩ fl`** from `fmapCols t u o nv x y = .ok (w, fl)`. -/
theorem fmapB_builds {A : Obj} {t u : QAtomicType} {o : Kernel.Op} {nv : USize} {X : Vals A nv}
    {x y : Arr t nv} {w : Arr u nv} {fl : Enc} {T' : Tab A (.atom u)}
    {Xcs : Cols} {n a b : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (ho : o ≠ .first) (hnul : o ≠ .null)
    (hf : t = .f32 ∨ t = .f64) (hu_fmt : u.storeFmt?.isSome)
    (hfm : fmapCols t u o nv x y = .ok (w, fl))
    (hk : Tab.keep (k := A) (v := .atom u) ⟨nv, X, w⟩ fl = .ok T')
    (hXcs : ColsOf A Xcs) (hn : rs[n]? = some (.size nv))
    (hX : (Cols.regs Xcs).mapM (fun i => rs[i]?) = some X.regVals)
    (ha : rs[a]? = some (Reg.put x.enc)) (hb : rs[b]? = some (Reg.put y.enc))
    (hop : (Reg.get? (Reg.put o) : Option Kernel.Op) = some o)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf A U.key → ColsOf (.atom u) U.val →
      TabHolds U T' (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' ((do
      let wr ← mapB o n a b u t (widen t) [(.ofF64 u, 0)]
      keepB ⟨n, Xcs, [.atom "" u wr]⟩ (← mapB .first n wr wr .u1 .i64 [] [(.ne, nulWord)])) >>= kk) rs out := by
  simp only [fmapCols, Bind.bind, Except.bind, Pure.pure, Except.pure] at hfm
  split at hfm; · cases hfm
  rename_i w0 hw0
  split at hfm; · cases hfm
  rename_i fl0 hfl0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hfm)
  obtain ⟨fw, hkw⟩ := colMap_kscan (colArr_ok hw0)
  obtain ⟨ffl, hkfl⟩ := colMap_kscan hfl0
  simp only [bind_assoc]
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds hn ha (enc_get_put _) hb (enc_get_put _) hop (qtype_get_put _) (qtype_get_put _)
      (by cases t <;> with_unfolding_all rfl) (by cases u <;> with_unfolding_all rfl) hkw) fun wr R1 hwr hE1 => ?_
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds (hE1 hn) hwr (enc_get_put _) hwr (enc_get_put _) (by rop) (qtype_get_put _) (qtype_get_put _)
      (by rop) (by rop) hkfl) fun bmr R2 hbmr hE2 => ?_
  have hW : ∀ K sel, whereCol nv fl0 = .ok (K, sel) → WhereAgree nv K fl0 sel := by
    intro K sel hwhere
    have hfmap : colMap .first nv w0.enc w0.enc .u1 .i64 [] [(.ne, nulWord)] = .ok fl0 := hfl0
    refine whereCol_agree (colMap_chain hfmap).2.2.1 (colMap_closed (by lockstep) hfmap).2.2
      (fun i hi => (nanFlag_spec hu_fmt hfl0 ⟨i, hi⟩).1) hwhere
  refine keepB_builds (a := A) (b := .atom u) (R := ⟨n, Xcs, [.atom "" u wr]⟩)
    hXcs ⟨"", wr, rfl⟩ ?_ hbmr hk hW hfo ?_
  · simp [TabB.regs, Cols.regs_append, Cols.regs, Col.regs, ValsB.regVals, ColB.enc, List.mapM_append,
      hE2 (hE1 hn), mapM_extends hE2 (mapM_extends hE1 hX), hE2 hwr]
  · intro fg2 U R hE3 hfg hG hOrd hks hvs hholds
    have hE : Extends rs R := fun h => hE3 (hE2 (hE1 h))
    obtain ⟨ys, rfl⟩ := hE.exists_app
    exact hkk fg2 U ys hfg hG hOrd (ColsOf.shape _ hXcs hks)
      (ColsOf.shape _ ⟨"", wr, rfl⟩ hvs) hholds

/-- **`floatOpB` builds `Tab.floatOp`** on unary and binary float operations. -/
theorem floatOpB_builds {s : String} {A B : Obj} {nv : USize} {X : Vals A nv} {T' : Tab A B}
    {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hu : Tab.floatOp s X = .ok T') (hcs : ColsOf A cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf A U.key → ColsOf B U.val →
      TabHolds U T' (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (floatOpB s A B n cs >>= kk) rs out := by
  unfold floatOpB
  rcases hl : floatOps.lookup s with _ | ⟨o, u0⟩
  · simp [Tab.floatOp, hl] at hu
  have hop : (Reg.get? (Reg.put o) : Option Kernel.Op) = some o := by
    simp only [floatOps, List.lookup] at hl
    repeat' split at hl
    all_goals first | (cases hl; rop) | cases hl
  simp only [Tab.floatOp, hl] at hu
  cases A <;> cases B <;> simp only at hu ⊢
  all_goals first | cases hu | skip
  · rename_i t u
    split at hu <;> try contradiction
    rename_i h
    rw [if_pos h]
    obtain ⟨⟨w, fl⟩, hfm, hk⟩ := Except.bind_eq_ok'.1 hu
    obtain ⟨p, e, rfl⟩ := hcs
    have he : rs[e]? = some (Reg.put X.enc) := by
      simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
      exact (mapM_get_cons hx).1
    simp only [col1, pure_bind]
    exact fmapB_builds (Tab.floatOps_ne hl).1 (Tab.floatOps_ne hl).2 h.2.1 h.2.2 hfm hk
      ⟨p, e, rfl⟩ hn hx he he hop hfo hkk
  · rename_i a b u
    cases a <;> cases b <;> simp only at hu ⊢
    all_goals first | cases hu | skip
    rename_i t t'
    split at hu <;> try contradiction
    rename_i h
    rw [if_pos h]
    obtain ⟨hr, rfl, hf, hu'⟩ := h
    obtain ⟨⟨w, fl⟩, hfm, hk⟩ := Except.bind_eq_ok'.1 hu
    obtain ⟨cs1, cs2, rfl, ⟨p, e, rfl⟩, ⟨q, f, rfl⟩⟩ := hcs
    have he : rs[e]? = some (Reg.put X.1.enc) := by
      simp only [List.cons_append, List.nil_append, Cols.regs, Col.regs, ValsB.regVals] at hx
      exact (mapM_get_cons hx).1
    have hf' : rs[f]? = some (Reg.put X.2.enc) := by
      simp only [List.cons_append, List.nil_append, Cols.regs, Col.regs, ValsB.regVals] at hx
      exact (mapM_get_cons (mapM_get_cons hx).2).1
    exact fmapB_builds (Tab.floatOps_ne hl).1 (Tab.floatOps_ne hl).2 hf hu' hfm hk
      ⟨_, _, rfl, ⟨p, e, rfl⟩, ⟨q, f, rfl⟩⟩ hn hx he hf'
      hop hfo hkk

end Rel.Lang.Plan
