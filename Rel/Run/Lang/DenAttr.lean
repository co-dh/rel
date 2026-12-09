module

public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Simp

/-! `rel_den`: the laws a generated `d.den : ⟦d⟧ρ = d.rel …` is proved by (`Embed.genRel`), beside `Tm.den` unfolded:
    a row's meaning as a `Core.Rel` term (`Prim.den_mapRow`), a bridge to Mathlib's spelling (`mapDen_eq_listRelator`),
    and every `d.den` generated before, so a definition's `den` reads its callees' `d.rel`. A law that turns a fold,
    `Λ` or row into `Core.Rel` is tagged `@[rel_den]` and every later program's `den` uses it. -/

register_simp_attr rel_den
