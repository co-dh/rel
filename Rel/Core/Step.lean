module



public import Rel.Core.Relator

public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.CongrExclamation
public meta import Lean.Elab.Tactic.BuiltinTactic public import Mathlib.Combinatorics.Quiver.Basic public meta import Mathlib.Combinatorics.Quiver.Basic public import Mathlib.CategoryTheory.Category.Basic public meta import Mathlib.CategoryTheory.Category.Basic

@[expose] public section

/-! `rel_step` and the simp sets it normalises with, below `Rel.Core.Allegory` so a class-level calc there uses it too; a
    law `Allegory.lean` declares is tagged at its declaration, so every importer of it normalises alike. -/

attribute [rel_norm]
  Relation.comp_assoc Relation.comp_eq Relation.eq_comp
  Rel.Core.Rel.rpair_comp_eq_rprodMap Rel.Core.Rel.rpair_fst_eq_rprodMap
  Rel.Core.Rel.rpair_snd_eq_rprodMap Rel.Core.Rel.junc_inl_inr_eq_liftRel
  Rel.Core.Rel.rpair_fst_snd Rel.Core.Rel.rprodMap_id
  Rel.Core.Rel.inl_inr_union_eq_liftRel
  Rel.Core.Rel.inl_inr_union
  -- the class level, as `Relation.comp_assoc`/`comp_eq`/`eq_comp` are the root's: a law over `[Allegory C]` normalises too
  CategoryTheory.Category.assoc CategoryTheory.Category.id_comp CategoryTheory.Category.comp_id

attribute [rel_recip]
  Relation.flip_comp flip_flip
  Rel.Core.Rel.rpair_proj_recip Rel.Core.Rel.rpair_fst_recip
  Rel.Core.Rel.rpair_snd_recip
  Std.Symm.flip_eq

/-- Close a solved or reflexive (`=`/`⊑`) goal. -/
macro "rel_done" : tactic =>
  `(tactic| (first | done | (rfl; done) | (exact le_refl _; done)))

/-- What is left of a Rel `calc` goal, normalised by `rel_recip` and `rel_norm`, closed as `tacStep`'s `closeNorm`
    does: solved, or two sides equal (`rfl` for `=`, `le_refl` for `⊑`). -/
macro "rel_fin" : tactic =>
  `(tactic| (
    (try simp only [rel_recip, rel_norm])
    first
      | rel_done
      | (simp only [Rel.Core.Rel.junc, rel_recip, rel_norm]; rel_done)))

/-- Close a goal or congruence subgoal directly by `h` (or its symmetry) or `rel_fin`. -/
macro "rel_leaf" h:ident : tactic =>
  `(tactic| (first | (exact $h:ident; done) | (exact ($h:ident).symm; done) | (apply $h:ident; done) | rel_fin))

/-- Close a normalised Rel `calc` goal with `h`, trying direct close, `=`, `←`, `⊑` (`grw +useKAbstract`), then
    `gcongr`/`congr!`; each rewrite carries its own `rel_fin` so a partial rewrite backtracks. -/
macro "rel_close" h:ident : tactic =>
  `(tactic| first
      | rel_leaf $h:ident
      | (rw [$h:ident]; rel_fin)
      | (rw [← $h:ident]; rel_fin)
      | (grw +useKAbstract [$h:ident]; rel_fin)
      | (gcongr <;> rel_leaf $h:ident)
      | (congr! <;> rel_leaf $h:ident))

/-- `t`, a variant of a step's law, read by `simp only [s,*]` and closed by `rel_close`. -/
macro "rel_try" "[" s:ident,* "]" t:term : tactic =>
  `(tactic| (have h := $t; (try simp only [$[$s:ident],*] at h); rel_close h))

/-- Unfold any one identifier from `[ds,*]` once in goal (`fail` when none applies). -/
syntax "rel_unfold_step" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| rel_unfold_step []) => `(tactic| fail)
  | `(tactic| rel_unfold_step [$d:ident]) => `(tactic| delta $d:ident)
  | `(tactic| rel_unfold_step [$d:ident, $ds:ident,*]) =>
    `(tactic| first | delta $d:ident | rel_unfold_step [$ds,*])

/-- Unfold any one identifier from `[ds,*]` once inside hypothesis `h` (`fail` when none applies). -/
syntax "rel_unfold_at_step" "[" ident,* "]" ident : tactic
macro_rules
  | `(tactic| rel_unfold_at_step [] $_:ident) => `(tactic| fail)
  | `(tactic| rel_unfold_at_step [$d:ident] $h:ident) =>
    `(tactic| first | delta $d:ident at $h:ident | unfold $d:ident at $h:ident)
  | `(tactic| rel_unfold_at_step [$d:ident, $ds:ident,*] $h:ident) =>
    `(tactic| first | delta $d:ident at $h:ident | unfold $d:ident at $h:ident | rel_unfold_at_step [$ds,*] $h)

open Lean Elab Tactic in
/-- Fail at the first of `[ds,*]` that names no local, constant or simp set: `rel_step` reads them under `try`, where a
    missing name is skipped and surfaces later as an unrelated mismatch. -/
elab "rel_names" "[" ds:ident,* "]" : tactic => withMainContext do
  for d in ds.getElems do
    let x := d.getId
    unless ((← getLCtx).findFromUserName? x).isSome || (← resolveGlobalName x).any (·.2.isEmpty) ||
        (← Meta.getSimpExtension? x).isSome do
      throwErrorAt d "rel_step: {x} is neither a local, a constant nor a simp set"

/-- Unfold `[ds,*]` (`delta` to a fixpoint for defs, `simp only` for locals/lemmas), normalise with `rel_recip` and
    `rel_norm` on goal and `L`, and try `L` in `rel_step`'s fixed order (`def`/`rfl`, `law`, `conv`, `law·Z`, `conv·Z`,
    `Z·law`, `Z·conv`), each for `=` then `⊑`. -/
macro "rel_step" "[" ds:ident,* "]" L:term : tactic =>
  `(tactic| (
    rel_names [$ds,*]
    (try repeat rel_unfold_step [$ds,*])
    -- grouped: an empty `$[…]*` beside other items drops the items after it (`rel_step []` then closed nothing)
    ($[try simp only [$ds:ident]]*
     skip)
    (try simp only [rel_recip, rel_norm])
    first
      | rel_fin
      | (have h := $L
         (try repeat rel_unfold_at_step [$ds,*] h)
         ($[try simp only [$ds:ident] at h]*
          skip)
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
           | rel_try [rel_norm] fun {δ} (Z : _root_.Rel δ _) => congrArg (Relation.Comp Z ·) h
           | rel_try [rel_norm] fun {δ} (Z : _root_.Rel δ _) => Rel.Core.Rel.comp_mono (le_refl Z) h
           | rel_try [rel_recip, rel_norm] fun {δ} (Z : _root_.Rel δ _) => congrArg (Relation.Comp Z ·) (congrArg flip h)
           | rel_try [rel_recip, rel_norm] fun {δ} (Z : _root_.Rel δ _) =>
               Rel.Core.Rel.comp_mono (le_refl Z) (Rel.Core.Rel.recip_mono h)
           -- the class level: `Category.assoc` normalises `h`'s side `A ≫ B` away from `A ≫ B ≫ Z`, so whisker it first
           | rel_try [rel_norm] fun {W} (Z : _ ⟶ W) => CategoryTheory.eq_whisker h Z
           | rel_try [rel_norm] fun {W} (Z : W ⟶ _) => CategoryTheory.whisker_eq Z h
           -- `Allegory` imports this module: its laws are named unhygienically, resolved where `rel_step` runs
           | rel_try [rel_norm] fun {W} (Z : _ ⟶ W) => $(Lean.mkIdent `Rel.Core.Allegory.comp_mono) h (le_refl Z)
           | rel_try [rel_norm] fun {W} (Z : W ⟶ _) => $(Lean.mkIdent `Rel.Core.Allegory.comp_mono) (le_refl Z) h
           | rel_try [rel_recip, rel_norm] congrArg $(Lean.mkIdent `Rel.Core.Allegory.recip) h
           | rel_try [rel_recip, rel_norm] $(Lean.mkIdent `Rel.Core.Allegory.recip_mono) h
           | (have hf := congrArg flip h
              (try simp only [rel_recip, rel_norm] at hf)
              have hZ := fun {δ : Type} (Z : _root_.Rel _ δ) => congrArg (Relation.Comp · Z) h
              (try simp only [rel_norm] at hZ)
              have hfZ := fun {δ : Type} (Z : _root_.Rel _ δ) => congrArg (Relation.Comp · Z) hf
              (try simp only [rel_recip, rel_norm] at hfZ)
              first
                | ((try rw [h]); (try rw [hf]); (try rw [hZ]); (try rw [hfZ]); rel_fin)
                | ((try rw [← h]); (try rw [← hf]); (try rw [← hZ]); (try rw [← hfZ]); rel_fin)))))
