import Rel.Programs.Prelude
import Rel.Lang.Laws.AopA6_1_RelSet

/-! # Laws of freyd §6.1 (`AOP/A6_1_RelSet.lean`), in Rel (laws: `Rel/Lang/Laws/AopA6_1_RelSet.lean`) -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude in
rel_program aopA6_1_RelSet where
    -- Freyd.Alg.RelSet.rprodMap_id_snd, 07-optimisation.typ:1319: `(𝟙×Q) π₂ = π₂ Q` for any relation `Q`
    theorem rprodIdSnd(Q : B ⟶ C) : (𝟙×Q) π₂ = π₂ Q by Rel.Lang.Tm.rprodIdSnd_den
    lean theorem rprodIdSnd' {α β γ : Type} (Q : _root_.Rel β γ) :
        Core.Rel.rprodMap (𝟙 α) Q ≫ Core.Rel.graph Prod.snd = Core.Rel.graph Prod.snd ≫ Q :=
      Core.Rel.ext fun p c => ⟨fun ⟨_, ⟨_, hq⟩, hc⟩ => ⟨_, rfl, hc ▸ hq⟩, fun ⟨_, hv, hq⟩ => ⟨(p.1, c), ⟨rfl, hv ▸ hq⟩, rfl⟩⟩

end Rel.Programs
