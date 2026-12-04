module

public import Rel.Lang.PlanSpecLam
public import Rel.RepCast

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`mixOpB` builds `Tab.mixOp`** on `i64` values: one `mapB .mix` on the input atom column. -/
theorem mixOpB_builds {nv : USize} {X : Vals (.atom .i64) nv} {u : Tab (.atom .i64) (.atom .i64)}
    {cs : Cols} {n : Nat} {fg : Array Fun × Array Fun} {rs : Array Val}
    {kk : TabB → Bld (Array Nat)} {out : Array Val}
    (hu : Tab.mixOp (A := .atom .i64) (B := .atom .i64) X = .ok u)
    (hcs : ColsOf (.atom .i64) cs) (hn : rs[n]? = some (.size nv))
    (hx : (Cols.regs cs).mapM (fun i => rs[i]?) = some X.regVals)
    (hfo : Ordered fg.1)
    (hkk : ∀ (fg2 : Array Fun × Array Fun) (U : TabB) (ys : Array Val), (∃ e, fg2.1 = fg.1 ++ e) →
      GExt I fg fg2 → Ordered fg2.1 → ColsOf (.atom .i64) U.key → ColsOf (.atom .i64) U.val →
      TabHolds U u (rs ++ ys) → ∃ fg', Builds abiOf I fg2 fg' (kk U) (rs ++ ys) out) :
    ∃ fg', Builds abiOf I fg fg' (mixOpB (.atom .i64) (.atom .i64) n cs >>= kk) rs out := by
  obtain ⟨s, hs, h⟩ := Except.bind_eq_ok'.1 hu
  cases h
  obtain ⟨f, hk⟩ := colMap_kscan (colArr_ok hs)
  obtain ⟨p, e, rfl⟩ := hcs
  have he : rs[e]? = some (Reg.put X.enc) := by
    simp only [Cols.regs, Col.regs, ValsB.regVals] at hx
    exact (mapM_get_cons hx).1
  unfold mixOpB
  simp only [col1, pure_bind, bind_assoc]
  refine Builds.bind1E (Free.mapB _ _ _ _ _ _ _ _)
    (mapB_builds hn he (enc_get_put _) he (enc_get_put _) (by rop) (qtype_get_put _) (qtype_get_put _)
      (by rop) (by rop) hk) fun r xs hr => by
    -- `mapB .mix n e e` writes the mix column in `r`; `kk` continues on the tab `⟨n, cs, [.atom "" .i64 r]⟩`
    refine hkk fg ⟨n, [.atom p .i64 e], [.atom "" .i64 r]⟩ xs ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨#[], rfl⟩
    · exact GExt.refl fg
    · exact hfo
    · exact ⟨p, e, rfl⟩
    · exact ⟨"", r, rfl⟩
    · have h1 : (rs ++ xs)[n]? = some (.size nv) := get_app hn
      have h2 : (rs ++ xs)[e]? = some (Reg.put X.enc) := get_app he
      simp [TabHolds, tabVals, TabB.regs, Cols.regs, Col.regs, ValsB.regVals, ColB.enc, h1, h2, hr]

end Rel.Lang.Plan
