module

public import Rel.Lang.RowB.CmpPairsB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`cmpOpB` builds `Tab.cmpOp`**: `cmpPairsB_builds`'s steps on the pair's two columns, the kept table the pairs. -/
theorem cmpOpB_builds {s : String} {A B : Obj} {nv : USize} {X : Vals A nv} {u : Tab A B}
    {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hu : Tab.cmpOp s X = .ok u) (hcs : ColsOf A cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals) (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf A U.key → ColsOf B U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (cmpOpB s A B n cs >>= kk) rs out := by
  rcases hl : cmpOps.lookup s with _ | lt
  · cases A <;> simp [Tab.cmpOp, hl] at hu
  cases A <;> try (simp [Tab.cmpOp, hl] at hu; done)
  rename_i A1 A2
  cases A1 <;> cases A2 <;> try (simp [Tab.cmpOp, hl] at hu; done)
  all_goals cases B <;> try (simp [Tab.cmpOp, hl] at hu; done)
  rename_i t t' B1 B2
  cases B1 <;> cases B2 <;> try (simp [Tab.cmpOp, hl] at hu; done)
  rename_i v v'
  simp only [Tab.cmpOp, hl] at hu
  split at hu <;> try contradiction
  rename_i h1
  split at hu <;> try contradiction
  rename_i h2
  split at hu <;> try contradiction
  rename_i h3
  subst t' v v'
  change Tab.cmpAt lt t X = .ok u at hu
  unfold Tab.cmpAt at hu
  obtain ⟨wa, hwa, h⟩ := Except.bind_eq_ok'.1 hu
  obtain ⟨wb, hwb, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨op, ho, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨bits, hm, hk⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨f, hscan⟩ := colMap_kscan hm
  have hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op := by
    cases t <;> simp only [Tab.ordOp, Pure.pure, Except.pure] at ho <;>
      try (split at ho <;> try contradiction)
    all_goals cases lt <;> simp [Bool.false_eq_true] at ho <;> subst op <;> rop
  obtain ⟨_, _, rfl, ⟨p, a, rfl⟩, ⟨q, b, rfl⟩⟩ := hcs
  have hcs : ColsOf (.prod (.atom t) (.atom t)) [.atom p t a, .atom q t b] :=
    ⟨_, _, rfl, ⟨p, a, rfl⟩, ⟨q, b, rfl⟩⟩
  have ha : rs[a]? = some (Reg.put X.1.enc) := by
    simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
    exact (mapM_get_cons hx).1
  have hb : rs[b]? = some (Reg.put X.2.enc) := by
    simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
    exact (mapM_get_cons (mapM_get_cons hx).2).1
  have hWide (e : Nat) : Free (wideB t n e) := by
    unfold wideB
    split
    · exact Free.pure _
    · exact Free.mapB _ _ _ _ _ _ _ _
  unfold cmpOpB
  simp only [hl, and_self, ↓reduceIte, ho, ofExc, pairCols, List.singleton_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, pure_bind, bind_assoc]
  refine Builds.bind1F (hWide a) (wideB_builds hn ha hwa) fun ra R1 hra E1 => ?_
  refine Builds.bind1F (hWide b) (wideB_builds (E1 hn) (E1 hb) hwb) fun rb R2 hrb E2 => ?_
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds (E2 (E1 hn)) (E2 hra) (enc_get_put _) hrb (enc_get_put _) hop
      (qtype_get_put _) (qtype_get_put _) reg_nil reg_nil hscan) fun rf R3 hrf E3 => ?_
  have E : Extends rs R3 := fun h => E3 (E2 (E1 h))
  refine keepB_builds (a := .prod (.atom t) (.atom t)) (b := .prod (.atom t) (.atom t)) hcs hcs
    (by simp [TabB.regs, Cols.regs, Col.regs, ValsB.regVals, ColB.enc, E hn, E ha, E hb]) hrf hk
    (fun _ _ => ordMask_agree ho hm) hfo ?_
  intro fg2 U R E4 hfg hG hOrd hks hvs hholds
  have hE : Extends rs R := fun h => E4 (E h)
  obtain ⟨ys, rfl⟩ := hE.exists_app
  exact hkk fg2 U ys hfg hG hOrd (ColsOf.shape _ hcs hks) (ColsOf.shape _ hcs hvs) hholds

end Rel.Lang.Plan
