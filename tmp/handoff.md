# REL-POWER-AOP handoff
- Done: Λ : A ⟶ B.P (Hom), τ = Λ 𝟙, setify = Λ(∋) (Row.setify), unelems removed everywhere; all hand-written modules build.
- Left: generated Rel/Programs/Prelude/SourceLean.lean (make gen-lean). LeanOut prints Tm.lam as (Λ R ≫ Row.elems);
  rel_hom unfolds it to lamDen R ≫ elemsDen° ≫ elemsDen, certified side has lamDen R; once rel_den rewrites lamDen ⊥/𝟙
  nothing cancels elemsDen° ≫ elemsDen. Fix tried: pre-rule @[rel_hom ↓] Λ_elems : Λ R ≫ elems = lamDen R in Hom
  (import Rel.Lang.Laws.Elems, no cycle). simp only [Λ_elems] makes no progress unless A or B is pinned (open).
- Lang.lamDen print is refused by the @[rel] vocabulary check.
- Embed Tm.diff printed \ (ldiv) on master; changed to - (pre-existing defect).
