import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Programs.Detab

rel_module

/-! # Companion rows of freyd §10.2 (`AOP/A10_2_Detab.lean`)

Ported: `expand_V` as `expandV`, stated over any `expand`, `fill`, `V`, `snoc` and guards, its four book reasons as
hypotheses.

The rows `run_detab` (10-greedy.typ:277) and `run_entab` (289) are the `test`s of `Rel/Programs/Detab.lean`; `run_input`
(273) only restated the input.

Not ported:
- Q_eq (Freyd.Alg.RelSet.Detab.Q_eq, 10-greedy.typ:108): `Q` is a relation by cases on `F(String)`; written `𝟙+(V×U)` it is its own definition, a syntactic identity
- detab_cata (10-greedy.typ:87): identifies the fold `⦇nil,expand⦈` with `graph detabFn`, a host function with no relation in Rel; needs the snoc-list relator F
- expand_V at the program (10-greedy.typ:48): its hypotheses `fill V° = fill`, `snoc V° ⊑ snoc ∪ π₁V°` are `col mod n` facts
  over unbounded columns; Programs.detab has `Col` = 0…24, where `fill` is partial at the bound
- detab_V_R (10-greedy.typ:49): the step "`init` is inductive, so `X ⊑ detab ∪ init X` gives `X ⊑ prefix detab`" has its
  `Inductive init` from `InitialAlgebra.alpha_member_inductive` at `listSnoc` with `PF.membership (foldF E)`; the row
  itself reads `V` and `prefix detab` at the book's `detab`, which `Programs.detab` does not define
- detab_prefix_false (10-greedy.typ:167): a negation `¬(detab prefix ⊑ R° detab)`; a theorem states an equation or inclusion, and the witness needs tab width 8, beyond the program's N
- detab_tupled, outl_loop (10-greedy.typ:187,203): need `loop'` and the host `loop` on lists; `loop` is a prelude definition over `foldI` that every proof must unfold;
  the tupling laws exist generically (`Core.InitialAlgebra.fold_split`, `fold_mutual`), but `Programs.detab` has no
  `col`/`tbc` rows to instantiate them at
- entab_branch, entab_laws_prefixed, entab_mono, entab_thin_condition (10-greedy.typ:178,153,164,162): instances of Theorem 10.1 / Proposition 10.1 at the snoc-list relator F; need a generic relator F (design pending)
- entab_triple (10-greedy.typ:259): `entab` is defined in Programs.detab as exactly `triple assocl π₁ (𝟙×blanks) cat`, a syntactic identity
- triple_fold (10-greedy.typ:247): `unfill` has no relational definition here
- tbc_col_fold (10-greedy.typ:235) is `tbcCol` below, and the tbc equations `tbcSnoc`; their column arithmetic on the
  bounded `Col` (`t ≤ c` invariant, `tc`/`count` agreement) is taken as hypotheses: a pointwise proof of it has no home,
  since every `Rel/Programs` module is a `rel_module` (calc only)
- rel_cands, rel_estC (10-greedy.typ:270,271): equate a host List enumeration with `expand°` and `Λ(expand°)est(V×U)`; the relation side is the only one in Rel
- detab_len_of_short, entab_unfill, expand_recip_snoc, fill_exists_iff, tbc_nil, tbc_snoc, detab_V, entab_laws, entab_V (host Nat/List statements or element quantifiers; rewrite needs `fill`, `unfill`, `tbc` as relations)
- run_cands, run_estC (10-greedy.typ:281,285): `cands`/`estC` are host List functions; `V×U` and `Λ(expand°)` are not defined in Programs.detab
-/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.Aop

variable {S C : Obj}

/-- companion §10.2 entab-expand-V (p.139), B&dM pp.249–250: `expand V° ⊑ expand ⊔ π₁ V°`. One step per hint: the
    definition of `expand` as its two guarded arms, `≫` distributes over `⊔`, `fill V° = fill` and
    `snoc V° ⊑ snoc ⊔ π₁ V°` (Exercise 10.4), the guard `nottab ⊑ 𝟙` dropped. -/
theorem expandV (expand snoc : S × C ⟶ S) (fill V : S ⟶ S) (istab nottab : S × C ⟶ S × C)
    (hexp : expand = istab ≫ π₁ ≫ fill ⊔ nottab ≫ snoc) (hfill : fill ≫ V° = fill)
    (hsnoc : snoc ≫ V° ≤ snoc ⊔ π₁ ≫ V°) (hnt : nottab ≤ 𝟙) :
    expand ≫ V° ≤ expand ⊔ π₁ ≫ V° :=
  calc expand ≫ V° = (istab ≫ π₁ ≫ fill ⊔ nottab ≫ snoc) ≫ V° := by rel_step [] hexp
    _ = istab ≫ π₁ ≫ fill ≫ V° ⊔ nottab ≫ snoc ≫ V° := by rel_step [] (Core.Rel.union_comp (istab ≫ π₁ ≫ fill) (nottab ≫ snoc) V°)
    _ = istab ≫ π₁ ≫ fill ⊔ nottab ≫ snoc ≫ V° := by rel_step [] hfill
    _ ≤ istab ≫ π₁ ≫ fill ⊔ nottab ≫ (snoc ⊔ π₁ ≫ V°) := by rel_step [] hsnoc
    _ = istab ≫ π₁ ≫ fill ⊔ (nottab ≫ snoc ⊔ nottab ≫ π₁ ≫ V°) := by rel_step [] (Core.Rel.comp_union nottab snoc (π₁ ≫ V°))
    _ ≤ istab ≫ π₁ ≫ fill ⊔ (nottab ≫ snoc ⊔ π₁ ≫ V°) := by rel_step [] hnt
    _ = (istab ≫ π₁ ≫ fill ⊔ nottab ≫ snoc) ⊔ π₁ ≫ V° := by rel_step [] (sup_assoc (istab ≫ π₁ ≫ fill) (nottab ≫ snoc) (π₁ ≫ V°))
    _ = expand ⊔ π₁ ≫ V° := by rel_step [] hexp


section EntabTbc

open Rel.Programs.Detab

variable (I : Col × Col ⟶ Col × Col)

/-- companion §10.2 entab-tbc-col (p.251), B&dM p.251, `col ⊑ ⦇⟨z, z⟩, tc⦈ π₂`: on the bounded `Col` the book's
    equation holds only on reachable states, so fusion (6.4) runs under `I π₂`, `I` a coreflexive invariant (`t ≤ c`);
    then `I ⊑ 𝟙` (`hI1`). Column arithmetic, as hypotheses: `z` starts inside `I` (`hz'`), and on `I`'s states `count`'s
    column is `tc`'s, inside `I` (`hI`). -/
theorem colLeTbcCol (hI1 : I ≫ π₂ ≤ π₂) (hz' : (z : Obj.one ⟶ Col) ≤ ⟨z, z⟩ ≫ I ≫ π₂) (hI : ((I ≫ π₂) × 𝟙) ≫ count ≤ tc ≫ I ≫ π₂) :
    col ≤ ⦇⟨z, z⟩, tc⦈ ≫ π₂ :=
  calc col ≤ ⦇⟨z, z⟩, tc⦈ ≫ I ≫ π₂ := by rel_step [col] (foldLFusion hz' hI)
    _ ≤ ⦇⟨z, z⟩, tc⦈ ≫ π₂ := by rel_step [] hI1

/-- companion §10.2 entab-tbc-col (p.251), B&dM p.251, the column: `⦇⟨z, z⟩, tc⦈ π₂ = col`; `⊑` by fusion (6.5) under
    `π₂`, `tc`'s column being `count`'s (`hc`), `⊒` by `colLeTbcCol`. -/
theorem tbcColSnd (hI1 : I ≫ π₂ ≤ π₂) (hz : (⟨z, z⟩ : Obj.one ⟶ Col × Col) ≫ π₂ ≤ z) (hc : tc ≫ π₂ ≤ (π₂ × 𝟙) ≫ count)
    (hz' : (z : Obj.one ⟶ Col) ≤ ⟨z, z⟩ ≫ I ≫ π₂) (hI : ((I ≫ π₂) × 𝟙) ≫ count ≤ tc ≫ I ≫ π₂) : ⦇⟨z, z⟩, tc⦈ ≫ π₂ = col :=
  calc ⦇⟨z, z⟩, tc⦈ ≫ π₂ = col := by rel_step [col] (le_antisymm (compLeFold hz hc) (colLeTbcCol I hI1 hz' hI))

/-- companion §10.2 entab-tbc-col (p.251), B&dM p.251: `⟨tbc, col⟩ = ⦇⟨z, z⟩, tc⦈`. The column by `tbcColSnd`; the fold
    is simple (`foldLSimple`: `⟨z, z⟩` and `tc` are), so it enters the pair (`mapCompPairGe`, `compPairLe`);
    `⟨π₁, π₂⟩ = 𝟙`. -/
theorem tbcCol (hI1 : I ≫ π₂ ≤ π₂) (hz : (⟨z, z⟩ : Obj.one ⟶ Col × Col) ≫ π₂ ≤ z) (hc : tc ≫ π₂ ≤ (π₂ × 𝟙) ≫ count)
    (hz' : (z : Obj.one ⟶ Col) ≤ ⟨z, z⟩ ≫ I ≫ π₂) (hI : ((I ≫ π₂) × 𝟙) ≫ count ≤ tc ≫ I ≫ π₂)
    (hzs : (⟨z, z⟩ : Obj.one ⟶ Col × Col)° ≫ ⟨z, z⟩ ≤ 𝟙) (hts : tc° ≫ tc ≤ 𝟙) :
    (⟨tbc, col⟩ : Ch.L ⟶ Col × Col) = ⦇⟨z, z⟩, tc⦈ :=
  calc (⟨tbc, col⟩ : Ch.L ⟶ Col × Col) = ⟨⦇⟨z, z⟩, tc⦈ ≫ π₁, ⦇⟨z, z⟩, tc⦈ ≫ π₂⟩ := by
        rel_step [tbc] (tbcColSnd I hI1 hz hc hz' hI)
    _ = ⦇⟨z, z⟩, tc⦈ ≫ ⟨π₁, π₂⟩ := by
        rel_step [] (le_antisymm (mapCompPairGe π₁ π₂ (foldLSimple hzs hts)) (compPairLe _ π₁ π₂))
    _ = ⦇⟨z, z⟩, tc⦈ := by rel_step [] (pairFstSnd (A := Col) (B := Col))

/-- companion §10.2 entab-tbc (p.251), B&dM p.251, the equations for `tbc`: `tbc [] = 0` and `tbc (x ⧺ [a])` is `tc`'s
    first component on `((tbc x, col x), a)`. Cancellation of the fold (5.12); `≫` distributes over `⊔`; `⟨z, z⟩ π₁ = z`;
    the fold is `⟨tbc, col⟩` (`tbcCol`). -/
theorem tbcSnoc (hI1 : I ≫ π₂ ≤ π₂) (hz : (⟨z, z⟩ : Obj.one ⟶ Col × Col) ≫ π₂ ≤ z) (hc : tc ≫ π₂ ≤ (π₂ × 𝟙) ≫ count)
    (hz' : (z : Obj.one ⟶ Col) ≤ ⟨z, z⟩ ≫ I ≫ π₂) (hI : ((I ≫ π₂) × 𝟙) ≫ count ≤ tc ≫ I ≫ π₂)
    (hzs : (⟨z, z⟩ : Obj.one ⟶ Col × Col)° ≫ ⟨z, z⟩ ≤ 𝟙) (hts : tc° ≫ tc ≤ 𝟙)
    (hz1 : (⟨z, z⟩ : Obj.one ⟶ Col × Col) ≫ π₁ = z) :
    tbc = e° ≫ z ⊔ Row.snoc° ≫ (⟨tbc, col⟩ × 𝟙) ≫ tc ≫ π₁ :=
  calc tbc = (e° ≫ ⟨z, z⟩ ⊔ Row.snoc° ≫ (⦇⟨z, z⟩, tc⦈ × 𝟙) ≫ tc) ≫ π₁ := by
        rel_step [tbc, e, nil] (foldLCancel (pair z z) tc)
    _ = e° ≫ ⟨z, z⟩ ≫ π₁ ⊔ Row.snoc° ≫ (⦇⟨z, z⟩, tc⦈ × 𝟙) ≫ tc ≫ π₁ := by
        rel_step [] (Core.Rel.union_comp (e° ≫ pair z z) (Row.snoc° ≫ (⦇pair z z, tc⦈ × 𝟙) ≫ tc) π₁)
    _ = e° ≫ z ⊔ Row.snoc° ≫ (⦇⟨z, z⟩, tc⦈ × 𝟙) ≫ tc ≫ π₁ := by rel_step [] hz1
    _ = e° ≫ z ⊔ Row.snoc° ≫ (⟨tbc, col⟩ × 𝟙) ≫ tc ≫ π₁ := by
        rel_step [] (tbcCol I hI1 hz hc hz' hI hzs hts)

end EntabTbc

end Rel.Programs.Aop
