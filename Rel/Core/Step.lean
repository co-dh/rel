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

/-- Close a normalised Rel `calc` goal with `h`, trying `=`, `←`, then `⊑` (`grw +useKAbstract`) in `Rel.Lang.Embed.tacStepAt`'s order so partial rewrites backtrack. -/
macro "rel_close" h:ident : tactic =>
  `(tactic| (
    first
      | (rw [$h:ident]; (try simp only [rel_norm]); first | done | (rfl; done) | (exact le_refl _; done))
      | (rw [← $h:ident]; (try simp only [rel_norm]); first | done | (rfl; done) | (exact le_refl _; done))
      | (grw +useKAbstract [$h:ident]; (try simp only [rel_norm]); first | done | (rfl; done) | (exact le_refl _; done))))

/-- Unfold `[ds,*]` (`delta` for defs, `simp only` for locals/lemmas), normalise with `rel_norm`, and try `L` in `Rel.Lang.Embed.tacStepAt`'s fixed order (`def`/`rfl`, `law`, `conv`, `law·Z`, `conv·Z`) via `rel_close`. -/
macro "rel_step" "[" ds:ident,* "]" L:term : tactic =>
  `(tactic| (
    $[try delta $ds:ident]*
    $[try simp only [$ds:ident]]*
    (try simp only [rel_norm])
    first
      | (first | done | (rfl; done) | (exact le_refl _; done))
      | (have h := $L
         (try simp only [rel_norm] at h)
         first
           | rel_close h
           | (have hc := congrArg flip h; (try simp only [rel_recip, rel_norm] at hc); rel_close hc)
           | (have hc := Rel.Core.Rel.recip_mono h; (try simp only [rel_recip, rel_norm] at hc); rel_close hc)
           | (have hz {δ} (Z : _root_.Rel _ δ) := congrArg (Relation.Comp · Z) h; (try simp only [rel_norm] at hz); rel_close hz)
           | (have hz {δ} (Z : _root_.Rel _ δ) := Rel.Core.Rel.comp_mono h (le_refl Z); (try simp only [rel_norm] at hz); rel_close hz)
           | (have hcz {δ} (Z : _root_.Rel _ δ) := congrArg (Relation.Comp · Z) (congrArg flip h); (try simp only [rel_recip, rel_norm] at hcz); rel_close hcz)
           | (have hcz {δ} (Z : _root_.Rel _ δ) := Rel.Core.Rel.comp_mono (Rel.Core.Rel.recip_mono h) (le_refl Z); (try simp only [rel_recip, rel_norm] at hcz); rel_close hcz))))
