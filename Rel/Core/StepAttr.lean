module

public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Simp

/-! Simp attributes `rel_norm` and `rel_recip` for `Rel.Core.Step`:
    `rel_norm` normalises `≫` associativity/identity and `rpair`-to-`rprodMap` folds (matching `Rel.Lang.Embed.denFold`);
    `rel_recip` pushes converse `°` through composition, union, products and pairs. -/

register_simp_attr rel_norm
register_simp_attr rel_recip
