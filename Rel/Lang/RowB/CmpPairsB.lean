module

public import Rel.Lang.PlanSpecLam
public import Rel.RepTabDiv
public import Rel.Lang.RowB.WideB

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- The order mask `colMap op nv a b` (`Tab.ordOp strict t = .ok op`) holds `0`/`1` words and no null,
    so `whereCol_agree` applies. -/
theorem ordMask_agree {strict : Bool} {t : QAtomicType} {op : Kernel.Op} {nv K : USize}
    {a b bits sel : Enc}
    (ho : Tab.ordOp strict t = .ok op) (hm : colMap op nv a b = .ok bits)
    (hw : whereCol nv bits = .ok (K, sel)) : WhereAgree nv K bits sel := by
  obtain ⟨hnf, hnull, hnulFold⟩ := Tab.ordOp_ne ho
  have hs : kscanStream op [(nv, a), (nv, b)] [] [] = false := by
    simp [kscanStream, hnf]
  have hN : op.nulFold = none ∨ ∀ p ∈ [(nv, a), (nv, b)], hasNul p.2 = false := Or.inl hnulFold
  obtain ⟨hsize, hget⟩ := colMap_get hm hs hnull hN
  refine whereCol_agree hsize (colMap_closed hs hm hN).2.2 (fun i hi => ?_) hw
  obtain ⟨v, hv, hg⟩ := hget i hi
  simp only [if_neg (by decide : QAtomicType.i64 ≠ .u1)] at hg
  rw [hg, Option.getD_some]
  have bit (e : Bool) : Kernel.Op.w e < 2 := by cases e <;> decide
  cases t <;> simp only [Tab.ordOp, Pure.pure, Except.pure] at ho <;>
    try (split at ho <;> try contradiction)
  all_goals
    cases strict <;> simp [Bool.false_eq_true] at ho <;> subst op <;>
      simp only [Kernel.Op.eval, Except.ok.injEq] at hv <;> rw [← hv] <;> exact bit _

/-- **`cmpB`'s final filter builds `Tab.cmpPairs`**: `wideB` on both columns, `mapB op`, and `keepB`. -/
theorem cmpPairsB_builds {strict : Bool} {t : QAtomicType} {op : Kernel.Op}
    {Tv u : Tab (.atom t) (.atom t)} {T : TabB} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (ho : Tab.ordOp strict t = .ok op) (hcp : Tab.cmpPairs op Tv = .ok u)
    (hTk : ColsOf (.atom t) T.key) (hTv : ColsOf (.atom t) T.val) (hT : TabHolds T Tv rs)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.atom t) U.key → ColsOf (.atom t) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg'
      ((do keepB T (← mapB op T.n (← wideB t T.n (← col1 T.key)) (← wideB t T.n (← col1 T.val)))) >>= kk) rs out := by
  unfold Tab.cmpPairs at hcp
  obtain ⟨wa, hwa, h⟩ := Except.bind_eq_ok'.1 hcp
  obtain ⟨wb, hwb, h⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨bits, hm, hk⟩ := Except.bind_eq_ok'.1 h
  obtain ⟨f, hscan⟩ := colMap_kscan hm
  have hop : (Reg.get? (Reg.put op) : Option Kernel.Op) = some op := by
    cases t <;> simp only [Tab.ordOp, Pure.pure, Except.pure] at ho <;>
      try (split at ho <;> try contradiction)
    all_goals cases strict <;> simp [Bool.false_eq_true] at ho <;> subst op <;> rop
  rcases T with ⟨n, cs, ds⟩
  obtain ⟨p, a, rfl⟩ := hTk
  obtain ⟨q, b, rfl⟩ := hTv
  change [n, a, b].mapM (fun i => rs[i]?) =
    some [.size Tv.n, Reg.put Tv.key.enc, Reg.put Tv.val.enc] at hT
  have hn := (mapM_get_cons hT).1
  have ha := (mapM_get_cons (mapM_get_cons hT).2).1
  have hb := (mapM_get_cons (mapM_get_cons (mapM_get_cons hT).2).2).1
  have hWide (e : Nat) : Free (wideB t n e) := by
    unfold wideB
    split
    · exact Free.pure _
    · exact Free.mapB _ _ _ _ _ _ _ _
  simp only [col1, pure_bind, bind_assoc]
  refine Builds.bind1F (hWide a) (wideB_builds hn ha hwa) fun ra R1 hra E1 => ?_
  refine Builds.bind1F (hWide b) (wideB_builds (E1 hn) (E1 hb) hwb) fun rb R2 hrb E2 => ?_
  refine Builds.bind1F (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds (E2 (E1 hn)) (E2 hra) (enc_get_put _) hrb (enc_get_put _) hop
      (qtype_get_put _) (qtype_get_put _) reg_nil reg_nil hscan) fun rf R3 hrf E3 => ?_
  refine keepB_builds (a := .atom t) (b := .atom t) ⟨p, a, rfl⟩ ⟨q, b, rfl⟩
    (mapM_extends E3 (mapM_extends E2 (mapM_extends E1 hT))) hrf hk
    (fun _ _ => ordMask_agree ho hm) hfo ?_
  intro fg2 U R E4 hfg hG hOrd hks hvs hholds
  have hE : Extends rs R := fun h => E4 (E3 (E2 (E1 h)))
  obtain ⟨ys, rfl⟩ := hE.exists_app
  exact hkk fg2 U ys hfg hG hOrd (ColsOf.shape _ ⟨p, a, rfl⟩ hks) (ColsOf.shape _ ⟨q, b, rfl⟩ hvs) hholds

end Rel.Lang.Plan
