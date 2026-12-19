module


@[expose] public section

/-! # Hylomorphisms of freyd §6.3 (`AOP/A6_3.lean`): no row ported

At the list datatype `α = [nil, snoc]`, `H = ⦇e,S⦈°⦇e',S'⦈` and the body `T° F(X) h` is `e°e' ∪ S°(X×𝟙)S'`.

Not ported:
- relCata_alpha (02-categories.typ:84): `⦇nil, snoc⦈ = 𝟙` only cites `Rel.Lang.Tm.fold_nil_snoc_den`, which stays in
  `Rel/Lang/Laws/AopA6_3.lean` (`nil`, `snoc` are prelude rows `Laws/Prog` cannot import).
- hylo_fixed (06-recursive.typ:120, 09-dynamic.typ:88): the law `Rel.Prog.hyloFix` of `Rel/Lang/Laws/Prog.lean`.
- hylo_eq_mu (06-recursive.typ:123): `μ` of a Lean function `fun X => S° ≫ F(X) ≫ R`; its two halves are
  `Rel.Prog.hyloFix` and `Rel.Prog.hyloLe`.
- hylo_body_coprod, hylo_eq_mu_coprod (06-recursive.typ:135,137): element quantifiers `∀`/`∃` in the statement.
-/
