import Rel.Lang.RelAttr
import Rel.Lang.Hom
import Rel.Lang.Laws.Prog
import Rel.Programs.Prelude.Lean

rel_module

/-! # Lists as a fixed point (`doc/list-as-fix.zh.typ`), the `rel_program listFix` rows as Lean declarations

Ported so far: `up`, `upLax`, `down`, `downLax`, `consNat`. The row laws are laws in `Rel/Lang/Laws/Prog.lean`:
`catNat`, `tauNat`, `typeFunctor`, `headLax` (as `atLax`), `dropOneLax` (as `tailLax`), `dropLastLax` (as `initLax`),
`takeLastLax` (as `lastLax`), `zipLax2` (as `zipLax`), `foldrCons` (as `foldRCons`); `forkLe` is `compPairLe`,
`catFork` is `Core.Rel.rpair_rprodMap` then `catNat`, `prodCross` is `Core.BiRelator.prod.map_comp`, `Fcomp`
`Lid` `Lmono` `Lconv` are `Rel.Lang.listRelator`'s fields, and `concatFold` is the prelude's definition of
`concat`.

Fold on non-empty lists (`Rel/Lang/Laws/Prog.lean`, section "Fold on non-empty lists"): `foldCancel'`, `foldUP'`,
`foldReflect'`, `foldLax'`, `alNat'`, `toListToNonEmpty`, `toNonEmptyToList`, `toListNonEmpty'`, `fmapNonEmpty`,
`alConvAl`, `alAlConv`, `alBridge` are laws of the same name; `lplusRelator` is a `Core.Relator` there (its fields are
`lplusId'` `lplusComp'` `lplusMono'` `lplusConv'`), `nonEmptyLaxF` is `foldLax`; `alSplit'` `upPremise'` were steps
of the old `foldUP'` proof, now inside `Prog.foldUP`; `alId'` is `rfl`; `juncComp` `inlJunc` `inrJunc` `juncRecipJunc`
are `Core.Rel.junc_comp` `inl_junc` `inr_junc` `junc_recip`; `prodComp'` `prodCrossR'` are
`Core.BiRelator.prod.map_comp`; `pairProdMap` is `Rel.Programs.Aop.pairProdMap`. `foldrNil`, `topNil`, `foldrFusion`, `foldFusion`, `fmapFusion`,
`tauEstPt` are Prog laws of the same name (fold and list sections), `nilF'` is `nilNat`, `concatNat'` is `concatNat`;
`tauEst` is `Core.MonoRelator.map_mono` of `tauEstPt` then `listRelator.map_comp` twice, and `catStep'` is `catNat`
then `Core.BiRelator.prod.map_comp`, both left as calc steps (a law combining two others is not stated). -/

open Rel Rel.Prog Rel.Prelude

namespace Rel.Programs.ListFix

variable {A B : Obj}

/-- `up`: the head moved to the end, `x :: xs ↦ xs ++ [x]`; `tail` replaces the old `drop({(∗,1)})`. -/
def up : A.L ⟶ A.L := ⟨tail, «at» 0 ≫ Λ 𝟙 ≫ elems⟩ ≫ cat

/-- `up` is lax natural: `L(S) up ⊑ up L(S)`. -/
theorem upLax (S : A ⟶ B) : L S ≫ up ≤ up ≫ L S :=
  calc L S ≫ up = (L S ≫ ⟨tail, «at» 0 ≫ Λ 𝟙 ≫ elems⟩) ≫ cat := by rel_step [up] rfl
    _ ≤ ⟨L S ≫ tail, L S ≫ «at» 0 ≫ Λ 𝟙 ≫ elems⟩ ≫ cat := Core.Rel.comp_mono (compPairLe _ _ _) le_rfl
    _ = ⟨L S ≫ tail, (L S ≫ «at» 0) ≫ Λ 𝟙 ≫ elems⟩ ≫ cat := by rel_step [] rfl
    _ ≤ ⟨tail ≫ L S, (L S ≫ «at» 0) ≫ Λ 𝟙 ≫ elems⟩ ≫ cat := Core.Rel.comp_mono (Core.Rel.rpair_mono (tailLax S) le_rfl) le_rfl
    _ ≤ ⟨tail ≫ L S, («at» 0 ≫ S) ≫ Λ 𝟙 ≫ elems⟩ ≫ cat :=
      Core.Rel.comp_mono (Core.Rel.rpair_mono le_rfl (Core.Rel.comp_mono (atLax 0 S) le_rfl)) le_rfl
    _ = ⟨tail ≫ L S, «at» 0 ≫ (Λ 𝟙 ≫ elems) ≫ L S⟩ ≫ cat := by rel_step [] (tauNat S)
    _ = ⟨tail, «at» 0 ≫ Λ 𝟙 ≫ elems⟩ ≫ (L S × L S) ≫ cat := by
      rel_step [pair, prod] (Core.Rel.rpair_rprodMap tail («at» 0 ≫ Λ 𝟙 ≫ elems) (L S) (L S))
    _ = up ≫ L S := by rel_step [up, cat] (catNat S)

/-- all but the last member: `xs ++ [x] ↦ xs`, undefined on `[]` -/
def init : A.L ⟶ A.L := snoc° ≫ π₁

/-- `down`: the last member moved to the front, `xs ++ [x] ↦ x :: xs`; `last` and `init` replace the old
    `take({(∗,-1)})` and `drop({(∗,-1)})`, both undefined on `[]` as `at(0)` was. -/
def down : A.L ⟶ A.L := ⟨last ≫ Λ 𝟙 ≫ elems, init⟩ ≫ cat

/-- `down` is lax natural: `L(S) down ⊑ down L(S)`. -/
theorem downLax (S : A ⟶ B) : L S ≫ down ≤ down ≫ L S :=
  calc L S ≫ down = (L S ≫ ⟨last ≫ Λ 𝟙 ≫ elems, init⟩) ≫ cat := by rel_step [down] rfl
    _ ≤ ⟨L S ≫ last ≫ Λ 𝟙 ≫ elems, L S ≫ init⟩ ≫ cat := Core.Rel.comp_mono (compPairLe _ _ _) le_rfl
    _ = ⟨(L S ≫ last) ≫ Λ 𝟙 ≫ elems, L S ≫ init⟩ ≫ cat := by rel_step [] rfl
    _ ≤ ⟨(last ≫ S) ≫ Λ 𝟙 ≫ elems, L S ≫ init⟩ ≫ cat :=
      Core.Rel.comp_mono (Core.Rel.rpair_mono (Core.Rel.comp_mono (lastLax S) le_rfl) le_rfl) le_rfl
    _ ≤ ⟨(last ≫ S) ≫ Λ 𝟙 ≫ elems, init ≫ L S⟩ ≫ cat :=
      Core.Rel.comp_mono (Core.Rel.rpair_mono le_rfl (initLax S)) le_rfl
    _ = ⟨last ≫ (Λ 𝟙 ≫ elems) ≫ L S, init ≫ L S⟩ ≫ cat := by rel_step [] (tauNat S)
    _ = ⟨last ≫ Λ 𝟙 ≫ elems, init⟩ ≫ (L S × L S) ≫ cat := by
      rel_step [pair, prod] (Core.Rel.rpair_rprodMap (last ≫ Λ 𝟙 ≫ elems) init (L S) (L S))
    _ = down ≫ L S := by rel_step [down, cat] (catNat S)

/-- `up` `down` on `N`: the list rows read through `toListN`. -/
def upN : A.vec n ⟶ A.vec n := toListN ≫ up ≫ toListN°
def downN : A.vec n ⟶ A.vec n := toListN ≫ down ≫ toListN°
/-- B&dM p.182: `moves = Λ(up ∪ 𝟙 ∪ down)`. -/
def moves : A.vec n ⟶ (A.vec n).P := Λ (upN ⊔ 𝟙 ⊔ downN)

/-- `cons` is natural: `cons L(S) = (S × L(S)) cons`, from `L` as the fold `⦇nil, (S × 𝟙) cons⦈ʳ`. -/
theorem consNat (S : A ⟶ B) : cons ≫ L S = (S × L S) ≫ cons :=
  calc cons ≫ L S = cons ≫ ⦇nil, (S × 𝟙) ≫ cons⦈ʳ := by rel_step [nil] (typeFunctor S)
    _ = (𝟙 × ⦇nil, (S × 𝟙) ≫ cons⦈ʳ) ≫ (S × 𝟙) ≫ cons := by
      rel_step [] (foldRCons nil ((S × 𝟙) ≫ cons))
    _ = (𝟙 × L S) ≫ (S × 𝟙) ≫ cons := by rel_step [nil] (typeFunctor S)
    _ = (S × L S) ≫ cons := by rel_step [prod] (Core.BiRelator.prod.map_comp (α := A.El) 𝟙 S (L S) 𝟙)

/-- `L⁺(R) toList = toList L(R)`: `L⁺` is `L` read on the arrays. -/
theorem lplusToList (R : A ⟶ B) : lplus R ≫ toList = toList ≫ L R :=
  calc lplus R ≫ toList = toList ≫ L R ≫ toNonEmpty ≫ toList := by rel_step [lplus, lplusRelator] rfl
    _ = toList ≫ L R ≫ dom («at» 0) := by rel_step [] (toNonEmptyToList (A := B))
    _ = toList ≫ dom («at» 0) ≫ L R := by rel_step [] (fmapNonEmpty R)
    _ = toList ≫ L R := by rel_step [] (toListNonEmpty (A := A))

/-- Solving `α X = Y` for `X`: `X = α° Y`, `α` being an isomorphism (`alConvAl`). -/
theorem alSolve {X : A.nonEmpty ⟶ B} {Y : Obj.F A A.nonEmpty ⟶ B} (h : Row.α ≫ X = Y) : X = Row.α° ≫ Y :=
  calc X = (Row.α° ≫ Row.α) ≫ X := by rel_step [] (alConvAl (A := A))
    _ = Row.α° ≫ Row.α ≫ X := by rel_step [] rfl
    _ = Row.α° ≫ Y := by rel_step [] h

end Rel.Programs.ListFix
