import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean
import Rel.Programs.Detab
import Rel.Lang.DetabDen

rel_module

/-! # Companion rows of freyd §10.2 (`AOP/A10_2_Detab.lean`)

Ported: `detab_V_R` (10.2.2b) as `detabV`, its induction step `detab ⊔ snoc° π₁ detab V° ⊑ R° detab` a hypothesis as the
companion cites it; `entab_mono`, `entab_thin_condition` (10.2.2c) as `entabMono`, `entabThinCondition` at
`listSnoc`'s base functor (`F = Sum.LiftRel`, `α = graph (listSnoc C).alpha`), with which `InitialAlgebra.greedy` gives `entab_laws`; `expand_V` as `expandV`, stated over any `expand`, `fill`, `V`, `snoc` and guards, its four book reasons as
hypotheses.

The rows `run_detab` (10-greedy.typ:277) and `run_entab` (289) are the `test`s of `Rel/Programs/Detab.lean`; `run_input`
(273) only restated the input.

Not ported:
- Q_eq (Freyd.Alg.RelSet.Detab.Q_eq, 10-greedy.typ:108): `Q` is a relation by cases on `F(String)`; written `𝟙+(V×U)` it is its own definition, a syntactic identity
- detab_cata (10-greedy.typ:87): identifies the fold `⦇nil,expand⦈` with `graph detabFn`, a host function with no relation in Rel; needs the snoc-list relator F
- expand_V at the program (10-greedy.typ:48): its hypotheses `fill V° = fill`, `snoc V° ⊑ snoc ∪ π₁V°` are `col mod n` facts
  over unbounded columns; Programs.detab has `Col` = 0…24, where `fill` is partial at the bound
- detab_prefix_false (10-greedy.typ:167): a negation `¬(detab prefix ⊑ R° detab)`; a theorem states an equation or inclusion, and the witness needs tab width 8, beyond the program's N
- detab_tupled, outl_loop (10-greedy.typ:187,203): need `loop'` and the host `loop` on lists; `loop` is a prelude definition over `foldI` that every proof must unfold;
  the tupling laws exist generically (`Core.InitialAlgebra.fold_split`, `fold_mutual`), but `Programs.detab` has no
  `col`/`tbc` rows to instantiate them at
- entab_branch, entab_laws_prefixed (10-greedy.typ:178,153): the Proposition 10.1 arm and the second `⊒` of (10.2.2c),
  which reads `Λ([nil, expand]°)` at a non-empty string as `Λ(expand°)`: a pointwise fact about `expand` with no law here
- entab_triple (10-greedy.typ:259): `entab` is defined in Programs.detab as exactly `triple assocl π₁ (𝟙×blanks) cat`, a syntactic identity
- triple_fold (10-greedy.typ:247): `unfill` has no relational definition here
- tbc_col_fold (10-greedy.typ:235) is `tbcCol` below, and the tbc equations `tbcSnoc`; their column arithmetic on the
  bounded `Col` is the bridge layer `Rel/Lang/DetabDen.lean`
- rel_cands, rel_estC (10-greedy.typ:270,271): equate a host List enumeration with `expand°` and `Λ(expand°)est(V×U)`; the relation side is the only one in Rel
- detab_len_of_short, entab_unfill, expand_recip_snoc, fill_exists_iff, tbc_nil, tbc_snoc, entab_V (host Nat/List statements or element quantifiers; rewrite needs `fill`, `unfill`, `tbc` as relations)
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
    _ = istab ≫ π₁ ≫ fill ≫ V° ⊔ nottab ≫ snoc ≫ V° := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (istab ≫ π₁ ≫ fill) (nottab ≫ snoc) V°)
    _ = istab ≫ π₁ ≫ fill ⊔ nottab ≫ snoc ≫ V° := by rel_step [] hfill
    _ ≤ istab ≫ π₁ ≫ fill ⊔ nottab ≫ (snoc ⊔ π₁ ≫ V°) := by rel_step [] hsnoc
    _ = istab ≫ π₁ ≫ fill ⊔ (nottab ≫ snoc ⊔ nottab ≫ π₁ ≫ V°) := by
        rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) nottab snoc (π₁ ≫ V°))
    _ ≤ istab ≫ π₁ ≫ fill ⊔ (nottab ≫ snoc ⊔ π₁ ≫ V°) := by rel_step [] hnt
    _ = (istab ≫ π₁ ≫ fill ⊔ nottab ≫ snoc) ⊔ π₁ ≫ V° := by
        rel_step [] (sup_assoc (istab ≫ π₁ ≫ fill) (nottab ≫ snoc) (π₁ ≫ V°))
    _ = expand ⊔ π₁ ≫ V° := by rel_step [] hexp


section EntabTbc

open Rel.Programs.Detab

/-- companion §10.2 entab-tbc-col (p.251), B&dM p.251, `col ⊑ ⦇⟨z, z⟩, tc⦈ π₂`: on the bounded `Col` the book's
    equation holds only on reachable states, so fusion (6.4) runs under the invariant `cor (leq Col.U)` (held blanks
    ≤ column: `zInv`, `countInv`); then the invariant is coreflexive. -/
theorem colLeTbcCol : col ≤ ⦇⟨z, z⟩, tc⦈ ≫ π₂ :=
  calc col ≤ ⦇⟨z, z⟩, tc⦈ ≫ cor (leq Col.U) ≫ π₂ := by rel_step [col] (foldLFusion zInv countInv)
    _ ≤ ⦇⟨z, z⟩, tc⦈ ≫ π₂ := by rel_step [cor] (domLeId (π₁ ≫ leq Col.U ⊓ π₂))

/-- companion §10.2 entab-tbc-col (p.251), B&dM p.251, the column: `⦇⟨z, z⟩, tc⦈ π₂ = col`; `⊑` by fusion (6.5) under
    `π₂`, `⟨z, z⟩ π₂ = z` as `z` is entire and `tc`'s column being `count`'s (`tcCount`), `⊒` by `colLeTbcCol`. -/
theorem tbcColSnd : ⦇⟨z, z⟩, tc⦈ ≫ π₂ = col :=
  calc ⦇⟨z, z⟩, tc⦈ ≫ π₂ = col := by
        rel_step [col]
          (le_antisymm (compLeFold (le_of_eq (Core.Rel.rpair_snd (zEntire (A := Obj.one)))) tcCount) colLeTbcCol)

/-- companion §10.2 entab-tbc-col (p.251), B&dM p.251: `⟨tbc, col⟩ = ⦇⟨z, z⟩, tc⦈`. The column by `tbcColSnd`; the fold
    is simple (`foldLSimple`: `⟨z, z⟩` and `tc` are), so it enters the pair (`mapCompPairGe`, `compPairLe`);
    `⟨π₁, π₂⟩ = 𝟙`. -/
theorem tbcCol : (⟨tbc, col⟩ : Ch.L ⟶ Col × Col) = ⦇⟨z, z⟩, tc⦈ :=
  calc (⟨tbc, col⟩ : Ch.L ⟶ Col × Col) = ⟨⦇⟨z, z⟩, tc⦈ ≫ π₁, ⦇⟨z, z⟩, tc⦈ ≫ π₂⟩ := by rel_step [tbc] tbcColSnd
    _ = ⦇⟨z, z⟩, tc⦈ ≫ ⟨π₁, π₂⟩ := by
        rel_step [] (le_antisymm (mapCompPairGe π₁ π₂ (foldLSimple (Core.Rel.rpair_simple zSimple zSimple) tcSimple))
          (compPairLe _ π₁ π₂))
    _ = ⦇⟨z, z⟩, tc⦈ := by rel_step [] (pairFstSnd (A := Col) (B := Col))

/-- companion §10.2 entab-tbc (p.251), B&dM p.251, the equations for `tbc`: `tbc [] = 0` and `tbc (x ⧺ [a])` is `tc`'s
    first component on `((tbc x, col x), a)`. Cancellation of the fold (5.12); `≫` distributes over `⊔`; `⟨z, z⟩ π₁ = z`
    as `z` is entire; the fold is `⟨tbc, col⟩` (`tbcCol`). -/
theorem tbcSnoc : tbc = e° ≫ z ⊔ Row.snoc° ≫ (⟨tbc, col⟩ × 𝟙) ≫ tc ≫ π₁ :=
  calc tbc = (e° ≫ ⟨z, z⟩ ⊔ Row.snoc° ≫ (⦇⟨z, z⟩, tc⦈ × 𝟙) ≫ tc) ≫ π₁ := by
        rel_step [tbc, e, nil] (foldLCancel (pair z z) tc)
    _ = e° ≫ ⟨z, z⟩ ≫ π₁ ⊔ Row.snoc° ≫ (⦇⟨z, z⟩, tc⦈ × 𝟙) ≫ tc ≫ π₁ := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (e° ≫ pair z z)
          (Row.snoc° ≫ (⦇pair z z, tc⦈ × 𝟙) ≫ tc) π₁)
    _ = e° ≫ z ⊔ Row.snoc° ≫ (⦇⟨z, z⟩, tc⦈ × 𝟙) ≫ tc ≫ π₁ := by
        rel_step [] (Core.Rel.rpair_fst (R := z (A := Obj.one)) (zEntire (A := Obj.one)))
    _ = e° ≫ z ⊔ Row.snoc° ≫ (⟨tbc, col⟩ × 𝟙) ≫ tc ≫ π₁ := by rel_step [] tbcCol

end EntabTbc


section EntabLaws

-- `α = graph (listSnoc C).alpha` and `F = Sum.LiftRel` are Core's names for the snoc algebra and the sum relator
open _root_.Rel.Core.Rel (graph)
open Rel.Lang (listSnoc)

/-- companion §10.2 entab-detab-V (10.2.2b) (p.141), B&dM p.249 `V detab ⊑ detab R` mirrored: `detab V° ⊑ R° detab`.
    `detab = [nil, snoc]° F(detab) [nil, expand]` is written as the fold's body `nil° nil ⊔ snoc° (detab × 𝟙) expand`
    (`foldBody`, `foldLCancel`). One step per row: the unfold (`hd`), `[R, S] Z = [R Z, S Z]` (`≫` over `⊔`),
    `nil V° = nil`, (10.2.2a) `expand V° ⊑ expand ⊔ π₁ V°` (`expandV`), the unfold read back with `⊔`, `π₁`
    natural, and the induction `detab ⊔ snoc° π₁ detab V° ⊑ R° detab` (`hind`). -/
theorem detabV (expand : C.L × C ⟶ C.L) (detab V R : C.L ⟶ C.L)
    (hd : detab = (nil (A := Obj.one))° ≫ nil ⊔ Row.snoc° ≫ (detab × 𝟙) ≫ expand)
    (hnil : (nil : Obj.one ⟶ C.L) ≫ V° = nil)
    (hexp : expand ≫ V° ≤ expand ⊔ π₁ ≫ V°) (hind : detab ⊔ Row.snoc° ≫ π₁ ≫ detab ≫ V° ≤ R° ≫ detab) :
    detab ≫ V° ≤ R° ≫ detab :=
  calc detab ≫ V° = ((nil (A := Obj.one))° ≫ nil ⊔ Row.snoc° ≫ (detab × 𝟙) ≫ expand) ≫ V° := by rel_step [] hd
    _ = (nil (A := Obj.one))° ≫ nil ≫ V° ⊔ Row.snoc° ≫ (detab × 𝟙) ≫ expand ≫ V° := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) ((nil (A := Obj.one))° ≫ nil)
          (Row.snoc° ≫ (detab × 𝟙) ≫ expand) V°)
    _ = (nil (A := Obj.one))° ≫ nil ⊔ Row.snoc° ≫ (detab × 𝟙) ≫ expand ≫ V° := by rel_step [] hnil
    _ ≤ (nil (A := Obj.one))° ≫ nil ⊔ Row.snoc° ≫ (detab × 𝟙) ≫ (expand ⊔ π₁ ≫ V°) := by rel_step [] hexp
    _ = (nil (A := Obj.one))° ≫ nil ⊔ (Row.snoc° ≫ (detab × 𝟙) ≫ expand ⊔ Row.snoc° ≫ (detab × 𝟙) ≫ π₁ ≫ V°) := by
        rel_step [] (Core.DistributiveAllegory.comp_sup (C := Core.RelObj) (Row.snoc° ≫ (detab × 𝟙)) expand (π₁ ≫ V°))
    _ = ((nil (A := Obj.one))° ≫ nil ⊔ Row.snoc° ≫ (detab × 𝟙) ≫ expand) ⊔ Row.snoc° ≫ (detab × 𝟙) ≫ π₁ ≫ V° := by
        rel_step [] (sup_assoc ((nil (A := Obj.one))° ≫ nil) (Row.snoc° ≫ (detab × 𝟙) ≫ expand)
          (Row.snoc° ≫ (detab × 𝟙) ≫ π₁ ≫ V°))
    _ = detab ⊔ Row.snoc° ≫ (detab × 𝟙) ≫ π₁ ≫ V° := by rel_step [] hd
    _ = detab ⊔ Row.snoc° ≫ π₁ ≫ detab ≫ V° := by rel_step [] (prodCompFstEntire detab (domId (A := C)))
    _ ≤ R° ≫ detab := hind

/-- `F(D, S) F(R, T) α = F(D R, S T) α` at the snoc base functor `F(X, Y) = 𝟙 + X × Y`, `α = [nil, snoc]` the
    algebra of `listSnoc`: `+` and `×` are bifunctors (`BiRelator.sum.map_comp`, `prodComp`). -/
theorem sumMapProd (D R : C.L ⟶ C.L) (S T : C ⟶ C) :
    Sum.LiftRel Eq (D × S) ≫ Sum.LiftRel Eq (R × T) ≫ graph (listSnoc C).alpha
      = Sum.LiftRel Eq (D ≫ R × S ≫ T) ≫ graph (listSnoc C).alpha :=
  calc Sum.LiftRel Eq (D × S) ≫ Sum.LiftRel Eq (R × T) ≫ graph (listSnoc C).alpha
    _ = Sum.LiftRel (Eq ≫ Eq) ((D × S) ≫ (R × T)) ≫ graph (listSnoc C).alpha := by
        rel_step [] (Core.BiRelator.sum.map_comp (α := Obj.one.El) (β := Obj.one.El) (γ := Obj.one.El) 𝟙 𝟙 (D × S)
          (R × T))
    _ = Sum.LiftRel Eq (D ≫ R × S ≫ T) ≫ graph (listSnoc C).alpha := by rel_step [] (prodComp D R S T)

/-- companion §10.2 entab-laws (10.2.2c) row 2 (p.141), `F(⊤,R)α⊑αR` read at `F(R)`: `snoc` adds one character to
    both sides whatever it is; `𝟙 ⊑ ⊤` on the character, then `hm`. `α` is typed at `F`'s carriers, since `calc`
    chains two `⊑` only on one relation type. -/
theorem entabMono (R : C.L ⟶ C.L)
    (hm : Sum.LiftRel Eq (R × (⊤ : C ⟶ C)) ≫ graph (α := Obj.one.El ⊕ (C.L × C).El) (β := C.L.El) (listSnoc C).alpha
      ≤ graph (α := Obj.one.El ⊕ (C.L × C).El) (β := C.L.El) (listSnoc C).alpha ≫ R) :
    Sum.LiftRel Eq (R × 𝟙) ≫ graph (α := Obj.one.El ⊕ (C.L × C).El) (β := C.L.El) (listSnoc C).alpha
      ≤ graph (α := Obj.one.El ⊕ (C.L × C).El) (β := C.L.El) (listSnoc C).alpha ≫ R :=
  calc Sum.LiftRel Eq (R × 𝟙) ≫ graph (α := Obj.one.El ⊕ (C.L × C).El) (β := C.L.El) (listSnoc C).alpha
    _ ≤ Sum.LiftRel Eq (R × (⊤ : C ⟶ C)) ≫ graph (α := Obj.one.El ⊕ (C.L × C).El) (β := C.L.El) (listSnoc C).alpha := by
        rel_step [] (le_top (α := C ⟶ C) (a := 𝟙))
    _ ≤ graph (α := Obj.one.El ⊕ (C.L × C).El) (β := C.L.El) (listSnoc C).alpha ≫ R := hm

/-- companion §10.2 entab-laws (10.2.2c) row 2 (p.141), Theorem 10.1's greedy condition at `Q ≜ 𝟙 + (V × U)`
    (Proposition 9.4): `F` of `V` then `detab°` is `detab°` then `R` (`hV`, `detabV` conversed), `U ⊑ ⊤`,
    `F(⊤,R)α⊑αR` (`hm`), and `R` reflexive for the `𝟙` arm (the prelude's `est(Q)` is `est(Q ⊔ 𝟙)`). Entab-laws
    `(μX : Λ([nil, expand]°) est(Q) F(X) [nil, snoc]) ⊑ Λ(detab°) est(R)` is then `InitialAlgebra.greedy` cited with
    this, `entabMono`, `H ≜ detab°` and `α` simple: no theorem restates it. -/
theorem entabThinCondition (detab V R : C.L ⟶ C.L) (U : C ⟶ C) (hR : 𝟙 ≤ R) (hV : V ≫ detab° ≤ detab° ≫ R)
    (hm : Sum.LiftRel Eq (R × (⊤ : C ⟶ C)) ≫ graph (listSnoc C).alpha ≤ graph (listSnoc C).alpha ≫ R) :
    (Sum.LiftRel Eq (V × U) ⊔ Eq) ≫ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha
      ≤ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha ≫ R :=
  calc (Sum.LiftRel Eq (V × U) ⊔ Eq) ≫ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha
    _ = Sum.LiftRel Eq (V × U) ≫ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha
      ⊔ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha := by
        rel_step [] (Core.DistributiveAllegory.sup_comp (C := Core.RelObj) (Sum.LiftRel Eq (V × U)) 𝟙
          (Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha))
    _ = Sum.LiftRel Eq (V ≫ detab° × U) ≫ graph (listSnoc C).alpha
      ⊔ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha := by
        rel_step [] (sumMapProd V detab° U 𝟙)
    _ ≤ Sum.LiftRel Eq (detab° ≫ R × U) ≫ graph (listSnoc C).alpha
      ⊔ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha := by
        rel_step [] hV
    _ ≤ Sum.LiftRel Eq (detab° ≫ R × ⊤) ≫ graph (listSnoc C).alpha
      ⊔ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha := by
        rel_step [] (le_top (a := U))
    _ = Sum.LiftRel Eq (detab° × 𝟙) ≫ Sum.LiftRel Eq (R × ⊤) ≫ graph (listSnoc C).alpha
      ⊔ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha := by
        rel_step [] (sumMapProd detab° R 𝟙 ⊤)
    _ ≤ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha ≫ R
      ⊔ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha := by
        rel_step [] hm
    _ ≤ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha ≫ R
      ⊔ Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha ≫ R := by
        rel_step [] hR
    _ = Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha ≫ R := by
        rel_step [] (sup_idem (Sum.LiftRel Eq (detab° × 𝟙) ≫ graph (listSnoc C).alpha ≫ R))

end EntabLaws

end Rel.Programs.Aop

