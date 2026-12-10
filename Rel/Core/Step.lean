module

public import Rel.Core.Relator
public import Rel.Core.StepAttr

@[expose] public section

section
set_option linter.dupNamespace false
namespace Rel.Core.Rel

theorem junc_inl_inr {α β : Type} :
    junc (inl : _root_.Rel α (α ⊕ β)) inr = @Eq (α ⊕ β) :=
  inl_inr_union

theorem flip_eq {α : Type} : flip (@Eq α) = @Eq α :=
  ext fun _ _ => eq_comm

theorem junc_sumMap_recip {α β γ δ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β δ) :
    flip (junc (Relation.Comp R inl) (Relation.Comp S inr)) =
      junc (Relation.Comp (flip R) inl) (Relation.Comp (flip S) inr) := by
  unfold junc
  simp only [recip_union, Relation.flip_comp, flip_flip, Relation.comp_assoc]

theorem junc_recip {α β γ : Type} (R : _root_.Rel α γ) (S : _root_.Rel β γ) :
    flip (junc R S) = (flip R ≫ inl) ⊔ (flip S ≫ inr) := by
  unfold junc
  simp only [recip_union, Relation.flip_comp, flip_flip]

end Rel.Core.Rel
end

attribute [rel_norm]
  Relation.comp_assoc Relation.comp_eq Relation.eq_comp
  Rel.Core.Rel.rpair_comp_eq_rprodMap Rel.Core.Rel.rpair_fst_eq_rprodMap
  Rel.Core.Rel.rpair_snd_eq_rprodMap
  Rel.Core.Rel.rprodMap_id Rel.Core.Rel.junc_inl_inr

attribute [rel_recip]
  Relation.flip_comp Rel.Core.Rel.recip_union flip_flip
  Rel.Core.Rel.rpair_proj_recip Rel.Core.Rel.rpair_fst_recip
  Rel.Core.Rel.rpair_snd_recip Rel.Core.Rel.rprodMap_recip
  Rel.Core.Rel.flip_eq Rel.Core.Rel.junc_sumMap_recip

attribute [rel_recip low] Rel.Core.Rel.junc_recip

/-- What is left of a Rel `calc` goal, normalised by `rel_recip` and `rel_norm`, closed as `tacStep`'s `closeNorm`
    does: solved, or two sides equal (`rfl` for `=`, `le_refl` for `⊑`). -/
macro "rel_fin" : tactic =>
  `(tactic| ((try simp only [rel_recip, rel_norm]); first | done | (rfl; done) | (exact le_refl _; done)))

/-- Close a normalised Rel `calc` goal with `h`, trying `exact`/`symm`, `=`, `←`, `⊑` (`grw +useKAbstract`), then
    `gcongr`/`congr!`; each rewrite carries its own `rel_fin` so a partial rewrite backtracks. -/
macro "rel_close" h:ident : tactic =>
  `(tactic| first
      | (exact $h:ident; done)
      | (exact ($h:ident).symm; done)
      | (rw [$h:ident]; rel_fin)
      | (rw [← $h:ident]; rel_fin)
      | (grw +useKAbstract [$h:ident]; rel_fin)
      | (gcongr <;> (first | (exact $h:ident; done) | (apply $h:ident; done) | rel_fin))
      | (congr! <;> (first | (exact $h:ident; done) | (exact ($h:ident).symm; done) | (apply $h:ident; done) | rel_fin)))

/-- `t`, a variant of a step's law, read by `simp only [s,*]` and closed by `rel_close`. -/
macro "rel_try" "[" s:ident,* "]" t:term : tactic =>
  `(tactic| (have h := $t; (try simp only [$[$s:ident],*] at h); rel_close h))

/-- Unfold `[ds,*]` (`delta` for defs, `simp only` for locals/lemmas), normalise with `rel_recip` and `rel_norm` on
    goal and `L`, and try `L` in `rel_step`'s fixed order (`def`/`rfl`, `law`, `conv`, `law·Z`, `conv·Z`), each for `=`
    then `⊑`. -/
macro "rel_step" "[" ds:ident,* "]" L:term : tactic =>
  `(tactic| (
    $[try delta $ds:ident]*
    $[try simp only [$ds:ident]]*
    (try simp only [rel_recip, rel_norm])
    first
      | rel_fin
      | (have h := $L
         $[try unfold $ds:ident at h]*
         $[try simp only [$ds:ident] at h]*
         (try simp only [rel_recip, rel_norm] at h)
         first
           | rel_close h
           | rel_try [rel_recip, rel_norm] congrArg flip h
           | rel_try [rel_recip, rel_norm] Rel.Core.Rel.recip_mono h
           | rel_try [rel_norm] fun {δ} (Z : _root_.Rel _ δ) => congrArg (Relation.Comp · Z) h
           | rel_try [rel_norm] fun {δ} (Z : _root_.Rel _ δ) => Rel.Core.Rel.comp_mono h (le_refl Z)
           | rel_try [rel_recip, rel_norm] fun {δ} (Z : _root_.Rel _ δ) => congrArg (Relation.Comp · Z) (congrArg flip h)
           | rel_try [rel_recip, rel_norm] fun {δ} (Z : _root_.Rel _ δ) =>
               Rel.Core.Rel.comp_mono (Rel.Core.Rel.recip_mono h) (le_refl Z)
           | (have hf := congrArg flip h
              (try simp only [rel_recip, rel_norm] at hf)
              have hZ := fun {δ : Type} (Z : _root_.Rel _ δ) => congrArg (Relation.Comp · Z) h
              (try simp only [rel_norm] at hZ)
              have hfZ := fun {δ : Type} (Z : _root_.Rel _ δ) => congrArg (Relation.Comp · Z) hf
              (try simp only [rel_recip, rel_norm] at hfZ)
              first
                | ((try rw [h]); (try rw [hf]); (try rw [hZ]); (try rw [hfZ]); rel_fin)
                | ((try rw [← h]); (try rw [← hf]); (try rw [← hZ]); (try rw [← hfZ]); rel_fin)))))
