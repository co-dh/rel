module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast
public import Rel.RepWFOps
public import Rel.RepTabArith
public import Rel.Lang.RowB.StepBI64
public import Rel.Lang.RowB.StepBFloat
public import Rel.Lang.RowB.ArithOvfB
public import Rel.Lang.RowB.NulStepB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`arithOpB` builds `Tab.arithOp`**: dispatches on `arithOps.lookup s` and object shape:
    plain atoms (`i64` with `stepB_i64_builds` + `arithOvfB_builds` + `keepB_builds`; `f32`/`f64` with
    `stepB_float_builds` + `keepB_builds`) and `1+i64` (`mapB_builds` when `o.nulFold = some`, else `nulStepB_builds`). -/
theorem arithOpB_builds {s : String} {A B : Obj} {nv : USize} {X : Vals A nv} {T' : Tab A B}
    {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hu : Tab.arithOp s X = .ok T') (hcs : ColsOf A cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf A U.key → ColsOf B U.val →
      TabHolds U T' (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (arithOpB s A B n cs >>= kk) rs out := by
  unfold arithOpB
  rcases hl : arithOps.lookup s with _ | k
  · cases A <;> simp [Tab.arithOp, hl] at hu
  cases A <;> try (simp [Tab.arithOp, hl] at hu; done)
  rename_i A1 A2
  cases A1 <;> cases A2 <;> try (simp [Tab.arithOp, hl] at hu; done)
  all_goals cases B <;> try (simp [Tab.arithOp, hl] at hu; done)
  · rename_i t t' u
    simp only [Tab.arithOp, hl] at hu
    split at hu <;> try contradiction
    rename_i h
    simp only
    rw [if_pos h]
    obtain ⟨ht, ht'⟩ := h
    subst t
    subst t'
    obtain ⟨⟨w, flag⟩, hs, hrest⟩ := Except.bind_eq_ok'.1 hu
    obtain ⟨_, hovf, hk⟩ := Except.bind_eq_ok'.1 hrest
    obtain ⟨_, _, rfl, ⟨p, a, rfl⟩, ⟨q, b, rfl⟩⟩ := hcs
    have hcs : ColsOf (.prod (.atom u) (.atom u)) [.atom p u a, .atom q u b] :=
      ⟨_, _, rfl, ⟨p, a, rfl⟩, ⟨q, b, rfl⟩⟩
    have ha : rs[a]? = some (Reg.put X.1.enc) := by
      simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
      exact (mapM_get_cons hx).1
    have hb : rs[b]? = some (Reg.put X.2.enc) := by
      simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
      exact (mapM_get_cons (mapM_get_cons hx).2).1
    have hPlain : (flag.raw .i64 nv).size = nv.toNat ∧ hasNul flag = false := by
      have andPlain {x y o : Enc} (h : colMap .and nv x y = .ok o) :
          (o.raw .i64 nv).size = nv.toNat ∧ hasNul o = false := by
        obtain ⟨_, hwf, hN⟩ := colMap_closed (by lockstep) h
        exact ⟨Rel.Verify.raw_size_wf (by decide) hwf, hN⟩
      have nePlain {x o : Enc} (h : colMap .first nv x x .i64 .i64 [] [(.ne, nulWord)] = .ok o) :
          (o.raw .i64 nv).size = nv.toNat ∧ hasNul o = false :=
        ⟨(colMap_post h).1, (colMap_closed (by lockstep) h).2.2⟩
      have nanPlain {x o : Enc} (h : nanFlag nv x = .ok o) :
          (o.raw .i64 nv).size = nv.toNat ∧ hasNul o = false := by
        have hm : colMap .first nv x x .u1 .i64 [] [(.ne, nulWord)] = .ok o := h
        exact ⟨(colMap_chain hm).2.2.1, (colMap_closed (by lockstep) hm).2.2⟩
      cases u <;> simp only [stepColsAt] at hs <;> try contradiction
      · simp only [stepCols, Bind.bind, Except.bind, Pure.pure, Except.pure] at hs
        repeat' first
          | contradiction
          | (obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj hs)
             first | exact andPlain (by assumption) | exact nePlain (by assumption))
          | split at hs
      all_goals
        obtain ⟨w0, _, h⟩ := Except.bind_eq_ok'.1 hs
        obtain ⟨fl, hfl, h⟩ := Except.bind_eq_ok'.1 h
        cases h
        exact nanPlain hfl
    have hW : ∀ K sel, whereCol nv flag = .ok (K, sel) → WhereAgree nv K flag sel :=
      fun K sel h => whereCol_agree hPlain.1 hPlain.2 (fun i hi => (stepColsAt_spec hs ⟨i, hi⟩).1) h
    have keep {R : Array Val} {rw rf : Nat} (E : Extends rs R)
        (hw : R[rw]? = some (Reg.put w.enc)) (hf : R[rf]? = some (Reg.put flag)) :
        ∃ fg', Builds abiOf I fg fg'
          (keepB ⟨n, [.atom p u a, .atom q u b], [.atom "" u rw]⟩ rf >>= kk) R out := by
      refine keepB_builds (a := .prod (.atom u) (.atom u)) (b := .atom u)
        hcs ⟨"", rw, rfl⟩ ?_ hf hk hW hfo ?_
      · simp [TabB.regs, Cols.regs, Col.regs, ValsB.regVals, ColB.enc, E hn, E ha, E hb, hw]
      · intro fg2 U S ES hfg hG hOrd hks hvs hholds
        have hE : Extends rs S := fun h => ES (E h)
        obtain ⟨ys, rfl⟩ := hE.exists_app
        exact hkk fg2 U ys hfg hG hOrd (ColsOf.shape _ hcs hks)
          (ColsOf.shape _ ⟨"", rw, rfl⟩ hvs) hholds
    have ht : u = .i64 ∨ u = .f32 ∨ u = .f64 := by
      cases u <;> first | decide | contradiction
    simp only [List.singleton_append, pairCols, List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind, bind_assoc]
    have hWide (t : QAtomicType) (e : Nat) : Free (wideB t n e) := by
      unfold wideB
      split
      · exact Free.pure _
      · exact Free.mapB _ _ _ _ _ _ _ _
    have hOfExc (a : Bld Nat) : ofExc (pure a : Except String (Bld Nat)) = pure a := rfl
    have floatFree (t : QAtomicType) (h : t = .f32 ∨ t = .f64) : Free (stepB t k n a b) := by
      rcases h with rfl | rfl
      all_goals
        unfold stepB
        dsimp only
        cases hF : fverbOne k with
        | some p =>
          rcases p with ⟨o, c⟩
          simp only
          exact Free.bind (Free.mapB _ _ _ _ _ _ _ _) fun _ =>
            Free.bind (Free.mapB _ _ _ _ _ _ _ _) fun _ => Free.pure _
        | none =>
          by_cases hmod : (k == Ew.imod) = true
          · simp only [hF, fverbBy, if_pos hmod, pure_bind, hOfExc, bind_assoc]
            repeat' first
              | with_reducible apply hWide
              | with_reducible apply Free.mapB
              | with_reducible apply Free.pure
              | (with_reducible refine Free.bind ?_ (fun _ => ?_))
          · simp only [hF, fverbBy, if_neg hmod, ofExc]
            exact Free.throw _
    rcases ht with rfl | rfl | rfl
    · have hFree : Free (stepB .i64 k n a b) := by
        unfold stepB
        dsimp only
        repeat' first
          | with_reducible apply Free.wordsB
          | with_reducible apply Free.mapB
          | with_reducible apply Free.pure
          | with_reducible apply Free.throw
          | (with_reducible refine Free.bind ?_ (fun _ => ?_))
          | split
      refine Builds.bind2F hFree (stepB_i64_builds hn ha hb hs) fun rw rf R hrw hrf E => ?_
      simp only [show (QAtomicType.i64 == .i64) = true by decide, ↓reduceIte]
      have hbld := arithOvfB_builds (I := I) (X := X) (E hn) (E ha) (E hb) hrf (by simpa using hovf)
        (kk := fun _ => keepB ⟨n, [.atom p .i64 a, .atom q .i64 b], [.atom "" .i64 rw]⟩ rf >>= kk)
        (fun S E' => keep (fun h => E' (E h)) (E' hrw) (E' hrf))
      simpa only [bind_assoc] using hbld
    all_goals
      refine Builds.bind2F (floatFree _ (by first | exact Or.inl rfl | exact Or.inr rfl)) (stepB_float_builds (by first | exact Or.inl rfl | exact Or.inr rfl) hn ha hb hs)
        fun rw rf R hrw hrf E => ?_
      simpa only [show (QAtomicType.f32 == .i64) = false by decide,
        show (QAtomicType.f64 == .i64) = false by decide, Bool.false_eq_true, ↓reduceIte, pure_bind] using
        keep E hrw hrf
  · rename_i a1 b1 a2 b2 a3 b3
    cases a1 <;> try (simp [Tab.arithOp, hl] at hu; done)
    cases b1 <;> try (simp [Tab.arithOp, hl] at hu; done)
    cases a2 <;> try (simp [Tab.arithOp, hl] at hu; done)
    cases b2 <;> try (simp [Tab.arithOp, hl] at hu; done)
    cases a3 <;> try (simp [Tab.arithOp, hl] at hu; done)
    cases b3 <;> try (simp [Tab.arithOp, hl] at hu; done)
    rename_i t1 t2 t3
    cases t1 <;> try (simp [Tab.arithOp, hl] at hu; done)
    cases t2 <;> try (simp [Tab.arithOp, hl] at hu; done)
    cases t3 <;> try (simp [Tab.arithOp, hl] at hu; done)
    obtain ⟨o, nb, nf, r, hWF, hverb, hr, rfl⟩ := Tab.arithOp_opt hl hu
    obtain ⟨_, _, rfl, ⟨p, a, rfl⟩, ⟨q, b, rfl⟩⟩ := hcs
    have ha : rs[a]? = some (Reg.put (X.1 : Opt .i64 nv).enc) := by
      simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
      exact (mapM_get_cons hx).1
    have hb : rs[b]? = some (Reg.put (X.2 : Opt .i64 nv).enc) := by
      simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
      exact (mapM_get_cons (mapM_get_cons hx).2).1
    have finish (rw : Nat) (R : Array Val) (hrw : R[rw]? = some (Reg.put r)) (E : Extends rs R) :
        ∃ fg', Builds abiOf I fg fg' (kk ⟨n, [.atom p .i64 a, .atom q .i64 b], [.atom "" .i64 rw]⟩) R out := by
      obtain ⟨ys, rfl⟩ := E.exists_app
      refine hkk fg _ ys ⟨#[], rfl⟩ (GExt.refl fg) hfo ⟨_, _, rfl, ⟨p, a, rfl⟩, ⟨q, b, rfl⟩⟩ ⟨"", rw, rfl⟩ ?_
      change [n, a, b, rw].mapM (fun i => (rs ++ ys)[i]?) =
        some [.size nv, Reg.put (X.1 : Opt .i64 nv).enc, Reg.put (X.2 : Opt .i64 nv).enc, Reg.put r]
      simp [E hn, E ha, E hb, hrw]
    simp only [hverb, List.singleton_append, pairCols, List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind, bind_assoc]
    split at hr
    · rename_i h
      rw [if_pos h]
      cases hs : kscan o false .i64 .i64 nv none [(nv, (X.1 : Opt .i64 nv).enc), (nv, (X.2 : Opt .i64 nv).enc)] with
      | error e => simp [hs, Functor.map, Except.map] at hr
      | ok res =>
        obtain ⟨r0, f⟩ := res
        simp [hs, Functor.map, Except.map] at hr
        subst r0
        have hop : (Reg.get? (Reg.put o) : Option Kernel.Op) = some o := by
          cases o <;> first | rop | cases h
        refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _) (mapB_builds hn ha (enc_get_put _) hb (enc_get_put _)
          hop (qtype_get_put _) (qtype_get_put _) reg_nil reg_nil hs) finish
    · rename_i h
      rw [if_neg h]
      have h := nulStepB_builds hn ha hb hr finish
      unfold nulStepB at h
      simpa only [bind_assoc, pure_bind] using h

end Rel.Lang.Plan
