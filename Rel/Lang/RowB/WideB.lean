module

public import Rel.Lang.PlanSpecLam

@[expose] public section

namespace Rel.Lang.Plan

open Rel Rel.Rep Rel.Kernel

variable {I : Array Fun × Array Fun → Prop} [FunsClosed I]

/-- **`wideB` builds `wideCol`**: returns the register as is when `widen t = []`, else `mapB .first`
    with post chain `widen t`. -/
theorem wideB_builds {fg : Array Fun × Array Fun} {rs : Array Val} {t : QAtomicType} {n a : Nat}
    {nv : USize} {av wv : Enc}
    (hn : rs[n]? = some (.size nv)) (ha : rs[a]? = some (Reg.put av))
    (hw : wideCol t nv av = .ok wv) :
    Builds abiOf I fg fg (do let r ← wideB t n a; Pure.pure #[r]) rs #[Reg.put wv] := by
  unfold wideB
  unfold wideCol at hw
  cases h : widen t with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    simp only [h, ↓reduceIte] at hw
    cases hw
    exact Builds.pure fun who => by simp [reg, ha]; rfl
  | cons x xs =>
    simp only [h, reduceCtorEq, ↓reduceIte] at hw
    obtain ⟨f, hk⟩ := colMap_kscan hw
    -- the chain is non-empty, so the `if` takes its `else` branch
    have hc : (x :: xs).isEmpty = false := rfl
    rw [hc]
    -- read the chain register back as `widen t`
    rw [← h] at hk
    rw [← h]
    exact mapB_builds
      (hn := hn) (ha := ha) (hga := enc_get_put av) (hb := ha) (hgb := enc_get_put av)
      (hop := by with_unfolding_all rfl)
      (hs := qtype_get_put t) (ht := qtype_get_put .i64)
      (hpre := by cases t <;> (with_unfolding_all rfl))
      (hpost := reg_nil)
      (hk := hk)

end Rel.Lang.Plan
