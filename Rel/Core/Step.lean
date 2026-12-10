module

public import Rel.Core.Relator
public import Rel.Core.StepAttr

@[expose] public section

attribute [rel_norm]
  Relation.comp_assoc Relation.comp_eq Relation.eq_comp
  Rel.Core.Rel.rpair_comp_eq_rprodMap Rel.Core.Rel.rpair_fst_eq_rprodMap
  Rel.Core.Rel.rpair_snd_eq_rprodMap

attribute [rel_recip]
  Relation.flip_comp Rel.Core.Rel.recip_union flip_flip
  Rel.Core.Rel.rpair_proj_recip Rel.Core.Rel.rpair_fst_recip
  Rel.Core.Rel.rpair_snd_recip Rel.Core.Rel.rprodMap_recip

/-- What is left of a Rel `calc` goal, normalised by `rel_norm`, closed as `tacStepAt`'s `closeNorm` does: solved, or
    two sides equal (`rfl` for `=`, `le_refl` for `⊑`). -/
macro "rel_fin" : tactic =>
  `(tactic| ((try simp only [rel_norm]); first | done | (rfl; done) | (exact le_refl _; done)))

/-- Close a normalised Rel `calc` goal with `h`, trying `=`, `←`, then `⊑` (`grw +useKAbstract`) in
    `Rel.Lang.Embed.tacStepAt`'s order; each rewrite carries its own `rel_fin` so a partial rewrite backtracks. -/
macro "rel_close" h:ident : tactic =>
  `(tactic| first
      | (rw [$h:ident]; rel_fin)
      | (rw [← $h:ident]; rel_fin)
      | (grw +useKAbstract [$h:ident]; rel_fin))

/-- `t`, a variant of a step's law, read by `simp only [s,*]` and closed by `rel_close`. -/
macro "rel_try" "[" s:ident,* "]" t:term : tactic =>
  `(tactic| (have h := $t; (try simp only [$[$s:ident],*] at h); rel_close h))

/-- Unfold `[ds,*]` (`delta` for defs, `simp only` for locals/lemmas), normalise with `rel_norm`, and try `L` in
    `Rel.Lang.Embed.tacStepAt`'s fixed order (`def`/`rfl`, `law`, `conv`, `law·Z`, `conv·Z`), each for `=` then `⊑`. -/
macro "rel_step" "[" ds:ident,* "]" L:term : tactic =>
  `(tactic| (
    $[try delta $ds:ident]*
    $[try simp only [$ds:ident]]*
    (try simp only [rel_norm])
    first
      | rel_fin
      | (have h := $L
         (try simp only [rel_norm] at h)
         first
           | rel_close h
           | rel_try [rel_recip, rel_norm] congrArg flip h
           | rel_try [rel_recip, rel_norm] Rel.Core.Rel.recip_mono h
           | rel_try [rel_norm] fun {δ} (Z : _root_.Rel _ δ) => congrArg (Relation.Comp · Z) h
           | rel_try [rel_norm] fun {δ} (Z : _root_.Rel _ δ) => Rel.Core.Rel.comp_mono h (le_refl Z)
           | rel_try [rel_recip, rel_norm] fun {δ} (Z : _root_.Rel _ δ) => congrArg (Relation.Comp · Z) (congrArg flip h)
           | rel_try [rel_recip, rel_norm] fun {δ} (Z : _root_.Rel _ δ) =>
               Rel.Core.Rel.comp_mono (Rel.Core.Rel.recip_mono h) (le_refl Z))))
