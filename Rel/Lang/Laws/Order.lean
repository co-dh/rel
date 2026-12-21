module 
 public meta import Rel.Lang.Den  public import Rel.Lang.DfnLaw public meta import Rel.Lang.DfnLaw @[expose] public section

namespace Rel.Lang

/-- The atomic prelude `≥` contains the identity on its universe when `≤` holds on each diagonal pair.
    For integer-stored atoms `ordAt_int` supplies that condition. -/
theorem Tm.geq_refl {t : QAtomicType} {m : USize} {U : Vals (.atom t) m}
    (hrefl : ∀ i, leAt t (U.row i) (U.row i) := by
      intro i
      exact ((Rel.Lang.ordAt_int (by decide)).2 _ _).2 (.inr rfl))
    (ρ : Val) [hc : Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.«≥», [.atom t], [0], .atom t, .atom t,
      ((Tm.leq (.var 0)).conv : Tm (.atom t) (.atom t))⟩] :
    Tm.den ρ ((Tm.uni U).comp Tm.id) ≤
      (Tm.den ρ ((Tm.call [0] `Rel.Prelude.prelude.«≥» (some `Rel.Prelude.prelude.«≥».conv) [.atom t]
        (Tm.leq (.var 0)).conv).arg (Tm.uni U))) := by
  simp only [Tm.den, Tm.argDen]; rw [hc.has]
  simp only [Tm.leq, Tm.den, Tm.argDen, Val.args, Val.bind, if_true, and_self, dif_pos,
    Prim.den_cmpRelRow, Relation.comp_eq]
  refine ?_
  rintro a b ⟨i, rfl, rfl⟩
  exact (leqDen_iff t _ _ _).2 ⟨⟨_, i, rfl, rfl⟩, ⟨_, i, rfl, rfl⟩, hrefl i⟩

end Rel.Lang
