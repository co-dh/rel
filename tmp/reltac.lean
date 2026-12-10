import Rel.Programs.ListFix

/-- Close a single Rel `calc` step by unfolding `[ds,*]`, normalizing `≫` associativity / identity /
    `rpair`-to-`rprodMap` folds (matching `Rel.Lang.Embed.denFold`), and trying the cited law `L` in
    `Rel.Lang.Embed.tacStepAt`'s fixed order:
    0. `def`/`rfl` (already closed after unfolding and normalization)
    1. `law` as written (`rw [h]`, `rw [← h]`, `grw +useKAbstract [h]`)
    2. `conv` (conversed via `congrArg flip h` / `Rel.Core.Rel.recip_mono h`)
    3. `law·Z` (lifted by universal tail `Z` via `congrArg (Relation.Comp · Z) h` / `Rel.Core.Rel.comp_mono h (le_refl Z)`)
    4. `conv·Z` (conversed + lifted by universal tail `Z`)
    Each branch normalizes the remaining goal and requires `done` so partial rewrites backtrack. -/
macro "rel_step" "[" ds:term,* "]" L:term : tactic =>
  `(tactic| (
    (try simp only [$[$ds:term],*, Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
      Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
      Rel.Core.Rel.rpair_snd_eq_rprodMap])
    first
      | (first | done | (rfl; done) | (exact le_refl _; done))
      | (have h := $L
         (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
           Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
           Rel.Core.Rel.rpair_snd_eq_rprodMap] at h)
         first
           -- 1. law as written (=, ←, ≤)
           | (rw [h]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           | (rw [← h]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           | (grw +useKAbstract [h]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           -- 2. conversed law (=, ←, ≤)
           | (have hc := congrArg flip h
              (try simp only [Relation.flip_comp, Rel.Core.Rel.recip_union, flip_flip,
                Rel.Core.Rel.rpair_proj_recip, Rel.Core.Rel.rpair_fst_recip,
                Rel.Core.Rel.rpair_snd_recip, Rel.Core.Rel.rprodMap_recip,
                Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hc)
              first
                | (rw [hc]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done))
                | (rw [← hc]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done)))
           | (have hc := Rel.Core.Rel.recip_mono h
              (try simp only [Relation.flip_comp, Rel.Core.Rel.recip_union, flip_flip,
                Rel.Core.Rel.rpair_proj_recip, Rel.Core.Rel.rpair_fst_recip,
                Rel.Core.Rel.rpair_snd_recip, Rel.Core.Rel.rprodMap_recip,
                Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hc)
              grw +useKAbstract [hc]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           -- 3. law lifted by universal tail Z (=, ←, ≤)
           | (have hz {δ} (Z : _root_.Rel _ δ) := congrArg (Relation.Comp · Z) h
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hz)
              first
                | (rw [hz]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done))
                | (rw [← hz]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done)))
           | (have hz {δ} (Z : _root_.Rel _ δ) := Rel.Core.Rel.comp_mono h (le_refl Z)
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hz)
              grw +useKAbstract [hz]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done))
           -- 4. conversed law lifted by universal tail Z (=, ←, ≤)
           | (have hcz {δ} (Z : _root_.Rel _ δ) := congrArg (Relation.Comp · Z) (congrArg flip h)
              (try simp only [Relation.flip_comp, Rel.Core.Rel.recip_union, flip_flip,
                Rel.Core.Rel.rpair_proj_recip, Rel.Core.Rel.rpair_fst_recip,
                Rel.Core.Rel.rpair_snd_recip, Rel.Core.Rel.rprodMap_recip,
                Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hcz)
              first
                | (rw [hcz]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done))
                | (rw [← hcz]
                   (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                     Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                     Rel.Core.Rel.rpair_snd_eq_rprodMap])
                   first | done | (rfl; done) | (exact le_refl _; done)))
           | (have hcz {δ} (Z : _root_.Rel _ δ) := Rel.Core.Rel.comp_mono (Rel.Core.Rel.recip_mono h) (le_refl Z)
              (try simp only [Relation.flip_comp, Rel.Core.Rel.recip_union, flip_flip,
                Rel.Core.Rel.rpair_proj_recip, Rel.Core.Rel.rpair_fst_recip,
                Rel.Core.Rel.rpair_snd_recip, Rel.Core.Rel.rprodMap_recip,
                Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap] at hcz)
              grw +useKAbstract [hcz]
              (try simp only [Relation.comp_assoc, Relation.comp_eq, Relation.eq_comp,
                Rel.Core.Rel.rpair_comp_eq_rprodMap, Rel.Core.Rel.rpair_fst_eq_rprodMap,
                Rel.Core.Rel.rpair_snd_eq_rprodMap])
              first | done | (rfl; done) | (exact le_refl _; done)))))
