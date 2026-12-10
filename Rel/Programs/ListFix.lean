import Rel.Programs.Prelude
import Rel.Core.Step
import Rel.Lang.Laws.ListFix
import Rel.Lang.Laws.AopA5_5
import Rel.Lang.Laws.AopA5_5_TypeFunctor
import Rel.Programs.Aop.A5_2
import Rel.Lang.Laws.AopA5_3
import Rel.Lang.Laws.AopA10_3_Tardy
import Rel.Lang.Laws.EstPoly

/-! # The list as `fix(1 + E×X)`: law rows and the naturality calcs (`doc/list-as-fix.zh.typ` §3, §4)

Not in the prelude: `Laws.ListFix → Laws.Cylinder → PreludeConcat → Programs.Prelude`. A program using them opens
`Rel.Programs.prelude Rel.Programs.listFix`. -/

namespace Rel.Programs
open scoped Rel.Core.Rel

open Rel.Programs.prelude Rel.Programs.aopA5_2 in
rel_program listFix where
    theorem foldrNil(e : 1 ⟶ B, S : A×B ⟶ B) : nil ⦇e, S⦈ʳ = ⊤ e by Rel.Lang.Tm.foldrNil_den
    theorem topNil : ⊤ nil = nil by Rel.Lang.Tm.topNil_den
    theorem foldrCons(e : 1 ⟶ B, S : A×B ⟶ B) : cons ⦇e, S⦈ʳ = (𝟙×⦇e, S⦈ʳ) S by Rel.Lang.Tm.foldrCons_den
    theorem foldrFusion(e : 1 ⟶ B, S : A×B ⟶ B, e' : 1 ⟶ C, S' : A×C ⟶ C, T : B ⟶ C) if e T = e', S T = (𝟙×T) S' then ⦇e, S⦈ʳ T = ⦇e', S'⦈ʳ by Rel.Lang.Tm.foldr_fusion_den
    theorem typeFunctor(S : A ⟶ B) : L(S) = ⦇nil, (S×𝟙)cons⦈ʳ by Rel.Lang.Tm.typeFunctor_den
    theorem prodCross(A : C ⟶ E, B : D ⟶ G) : (𝟙×B)(A×𝟙) = A×B := calc
      (𝟙×B)(A×𝟙)
        = := pairProdMap(π₁, π₂ B, A, 𝟙)
      A×B
    lean theorem prodCrossR' {C E D G : Obj} (R0 : _root_.Rel C.El E.El) (R1 : _root_.Rel D.El G.El) : Core.Rel.rprodMap R0 Eq ≫ Core.Rel.rprodMap Eq R1 = Core.Rel.rprodMap R0 R1 := calc
        (Core.Rel.rprodMap R0 Eq ≫ Core.Rel.rprodMap Eq R1 : _root_.Rel (C.El × D.El) (E.El × G.El))
        _ = (Core.Rel.rprodMap R0 R1 : _root_.Rel (C.El × D.El) (E.El × G.El)) := by rel_step [] (pairProdMap.rel (A := C.prod D) (B := E) (C := D) (D := E) (E := G) (Core.Rel.graph Prod.fst ≫ R0) (Core.Rel.graph Prod.snd) (Eq) R1)
    lean theorem foldrCons' {A B : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (Obj.prod A B).El B.El) :
        Core.Rel.graph (fun p : (Obj.prod A (.arr A)).El => p.1 :: p.2) ≫ Rel.Lang.foldrDen (𝟙 _ ⊓ e° ≫ e) S =
          Core.Rel.rprodMap (𝟙 _) (Rel.Lang.foldrDen (𝟙 _ ⊓ e° ≫ e) S) ≫ S :=
      Rel.Lang.consDen_foldrDen _ _
    lean theorem foldrFusion' {A B C : Obj} (e : _root_.Rel Obj.one.El B.El) (S : _root_.Rel (Obj.prod A B).El B.El)
        (e' : _root_.Rel Obj.one.El C.El) (S' : _root_.Rel (Obj.prod A C).El C.El) (T : _root_.Rel B.El C.El)
        (he : e ≫ T = e') (hS : S ≫ T = Core.Rel.rprodMap (𝟙 _) T ≫ S') :
        Rel.Lang.foldrDen (𝟙 _ ⊓ e° ≫ e) S ≫ T = Rel.Lang.foldrDen (𝟙 _ ⊓ e'° ≫ e') S' :=
      Rel.Lang.foldrDen_fusion_eq (Rel.Lang.ranRange e) (Rel.Lang.ranRange e') he hS
    lean theorem typeFunctor' {A B : Obj} (S : _root_.Rel A.El B.El) :
        Rel.Lang.listRelator.map S =
          Rel.Lang.foldrDen (𝟙 _ ⊓ (Rel.Lang.nilDen : _root_.Rel Obj.one.El (List B.El))° ≫ Rel.Lang.nilDen)
            (Core.Rel.rprodMap S (𝟙 _) ≫ Core.Rel.graph fun p : (Obj.prod B (.arr B)).El => p.1 :: p.2) := by
      rw [← Rel.Lang.mapDen_eq_listRelator]
      exact Rel.Lang.foldrDen_seed _ fun u => (Iff.trans ⟨fun ⟨_, h⟩ => ⟨(), h⟩, fun ⟨_, h⟩ => ⟨u, h⟩⟩
        (Rel.Lang.ranRange Rel.Lang.nilDen u).symm)
    theorem zipLax2(S : A ⟶ B, T : C ⟶ D) : (L(S)×L(T)) zip ⊑ zip L(S×T) by Rel.Lang.Tm.zipLax2_den
    theorem tauNat(S : A ⟶ B) : τ elems L(S) = S τ elems by Rel.Lang.Tm.tauNat_den
    theorem fold1Fmap(f : C ⟶ A, w : A ⟶ B, S : A×B ⟶ B) : L(f) fold1(w, S) = fold1(f w, (f×𝟙) S) by Rel.Lang.Tm.fold1Fmap_den
    theorem fold1Lax(w : A ⟶ B, S : A×B ⟶ B, w' : A ⟶ C, S' : A×C ⟶ C, T : C ⟶ B) if w ⊑ w' T, (𝟙×T) S ⊑ S' T then fold1(w, S) ⊑ fold1(w', S') T by Rel.Lang.Tm.fold1Lax_den
    theorem Fcomp(A : C ⟶ D, B : D ⟶ E) : L(A)L(B) = L(A B) by Rel.Lang.Tm.Fcomp_den
    theorem Lmono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then L(R) ⊑ L(S) by Rel.Lang.Tm.fmap_mono_den
    theorem Lconv(R : A ⟶ B) : L(R)° = L(R°) by Rel.Lang.Tm.fmap_recip_den
    theorem Lid : L(𝟙) = 𝟙 by Rel.Lang.Tm.fmap_id_den
    -- `est` of a singleton is its member: `F(τ) ⊑ F(τ τ) F(est(S))`
    theorem tauEstPt(S : [A] ⟶ [A]) : τ elems ⊑ τ elems τ elems est(S) by Rel.Lang.Tm.tauEstPt_den
    theorem tauEst(S : [A] ⟶ [A]) : L(τ elems) ⊑ L(τ elems τ elems) L(est(S)) := calc
      L(τ elems)
        ⊑ := tauEstPt(S)
      L(τ elems τ elems est(S))
        = := Fcomp(τ elems τ elems, est(S))
      L(τ elems τ elems) L(est(S))
    theorem fold1UP(w : A ⟶ B, S : A×B ⟶ B, X : [A] ⟶ B) if X = (τ elems)°w ∪ (cons°(𝟙×X)S) then X = fold1(w, S) by Rel.Lang.Tm.fold1UP_den
    theorem fold1NonEmpty(w : A ⟶ B, S : A×B ⟶ B) : nonEmpty fold1(w, S) = fold1(w, S) by Rel.Lang.Tm.fold1NonEmpty_den
    theorem fold1Tau(w : A ⟶ B, S : A×B ⟶ B) : τ elems fold1(w, S) = w by Rel.Lang.Tm.fold1Tau_den
    theorem fold1Cons(w : A ⟶ B, S : A×B ⟶ B) : (𝟙×nonEmpty) cons fold1(w, S) = (𝟙×fold1(w, S)) S by Rel.Lang.Tm.fold1Cons_den
    lean theorem fold1Fmap' {C A B : Obj} (f : _root_.Rel C.El A.El) (w : _root_.Rel A.El B.El)
        (S : _root_.Rel (Obj.prod A B).El B.El) :
        Rel.Lang.listRelator.map f ≫ Rel.Lang.fold1Den w S =
          Rel.Lang.fold1Den (f ≫ w) (Core.Rel.rprodMap f (𝟙 _) ≫ S) := by
      rw [← Rel.Lang.mapDen_eq_listRelator]
      exact Rel.Lang.fold1Den_fmap f w S
    lean theorem fold1Lax' {A B C : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (Obj.prod A B).El B.El)
        (w' : _root_.Rel A.El C.El) (S' : _root_.Rel (Obj.prod A C).El C.El) (T : _root_.Rel C.El B.El)
        (hw : w ≤ w' ≫ T) (hS : Core.Rel.rprodMap (𝟙 _) T ≫ S ≤ S' ≫ T) :
        Rel.Lang.fold1Den w S ≤ Rel.Lang.fold1Den w' S' ≫ T :=
      Rel.Lang.fold1Den_lax hw hS
    lean theorem fold1UP' {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (Obj.prod A B).El B.El)
        (X : _root_.Rel (List A.El) B.El)
        (h : X = (Core.Rel.graph fun a : A.El => [a])° ≫ w ⊔
          (Core.Rel.graph fun p : (Obj.prod A (.arr A)).El => p.1 :: p.2)° ≫ Core.Rel.rprodMap (𝟙 _) X ≫ S) :
        X = Rel.Lang.fold1Den w S :=
      Rel.Lang.fold1Den_UP h
    lean theorem fold1NonEmpty' {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (Obj.prod A B).El B.El) :
        (fun xs ys : List A.El => ys = xs ∧ 0 < xs.length) ≫ Rel.Lang.fold1Den w S = Rel.Lang.fold1Den w S :=
      Rel.Lang.fold1Den_nonEmpty w S
    lean theorem fold1Cons' {A B : Obj} (w : _root_.Rel A.El B.El) (S : _root_.Rel (Obj.prod A B).El B.El) :
        Core.Rel.rprodMap (𝟙 _) (fun xs ys : List A.El => ys = xs ∧ 0 < xs.length) ≫
            Core.Rel.graph (fun p : (Obj.prod A (.arr A)).El => p.1 :: p.2) ≫ Rel.Lang.fold1Den w S =
          Core.Rel.rprodMap (𝟙 _) (Rel.Lang.fold1Den w S) ≫ S :=
      Rel.Lang.fold1Den_consNE w S
    lean theorem prodCross' {C E D G : Obj} (A : _root_.Rel C.El E.El) (B : _root_.Rel D.El G.El) :
        Core.Rel.rprodMap (𝟙 C.El) B ≫ Core.Rel.rprodMap A (𝟙 G.El) = Core.Rel.rprodMap A B := calc
      Core.Rel.rprodMap (𝟙 C.El) B ≫ Core.Rel.rprodMap A (𝟙 G.El)
      _ = Core.Rel.rprodMap A B := by
        rel_step [] (pairProdMap.rel (A := C.prod D) (Core.Rel.graph Prod.fst)
          (Core.Rel.graph Prod.snd ≫ B) A (𝟙 G.El))
    lean theorem upLax' {A B : Obj} (S : _root_.Rel A.El B.El) :
        Rel.Lang.listRelator.map S ≫ up ≤ up ≫ Rel.Lang.listRelator.map S := by
      let drop1 {X : Obj} : _root_.Rel (List X.El) (List X.El) :=
        drop
          (Rel.Rep.rep
            (Rel.Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                (Rel.Lang.Gen.oneV false (USize.ofNat 1))
                (Rel.Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [1] rfl)).1)
      let at0 (X : Obj) : _root_.Rel (List X.El) X.El :=
        Core.Rel.rpair Eq
            (⊤ ≫
              Rel.Rep.rep
                (Rel.Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1)
                    (Rel.Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] rfl)
                    (Rel.Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] rfl)).1) ≫
          Rel.Lang.atOn X (Obj.atom QAtomicType.i64)
      calc Rel.Lang.listRelator.map S ≫ up
        _ = Rel.Lang.listRelator.map S ≫ Core.Rel.rpair drop1 (at0 B ≫ Core.Rel.graph fun a => [a]) ≫
              Core.Rel.graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
          rel_step [up, drop1, at0] rfl
        _ ≤ Core.Rel.rpair (Rel.Lang.listRelator.map S ≫ drop1)
              (Rel.Lang.listRelator.map S ≫ at0 B ≫ Core.Rel.graph fun a => [a]) ≫
              Core.Rel.graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
          rel_step [] (forkLe.rel (A := A.arr) (B := B.arr) (C := B.arr) (D := B.arr)
            (Rel.Lang.listRelator.map S) drop1 (at0 B ≫ Core.Rel.graph fun a => [a]))
        _ ≤ Core.Rel.rpair (drop1 ≫ Rel.Lang.listRelator.map S)
              (Rel.Lang.listRelator.map S ≫ at0 B ≫ Core.Rel.graph fun a => [a]) ≫
              Core.Rel.graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
          rel_step [] (dropOneLax.rel S)
        _ ≤ Core.Rel.rpair (drop1 ≫ Rel.Lang.listRelator.map S)
              (at0 A ≫ S ≫ Core.Rel.graph fun a => [a]) ≫
              Core.Rel.graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
          rel_step [at0] (headLax.rel S)
        _ = Core.Rel.rpair (drop1 ≫ Rel.Lang.listRelator.map S)
              (at0 A ≫ (Core.Rel.graph fun a => [a]) ≫ Rel.Lang.listRelator.map S) ≫
              Core.Rel.graph fun p : List B.El × List B.El => p.1 ++ p.2 := by
          rel_step [] (tauNat.rel S)
        _ = Core.Rel.rpair drop1 (at0 A ≫ Core.Rel.graph fun a => [a]) ≫
              (Core.Rel.graph fun p : List A.El × List A.El => p.1 ++ p.2) ≫ Rel.Lang.listRelator.map S := by
          rel_step [] (catFork.rel (C := A.arr) (A := A) (B := B) drop1
            (at0 A ≫ Core.Rel.graph fun a => [a]) S)
        _ = up ≫ Rel.Lang.listRelator.map S := by
          rel_step [up, drop1, at0] rfl
    theorem catNat(S : A ⟶ B) : (L(S)×L(S)) cat = cat L(S) by Rel.Lang.Tm.catNat_den
    theorem concatFold : ⦇nil, cat⦈ = concat by Rel.Lang.Tm.concatFold_den
    lean theorem nilF' {A B «nilF#0» : Obj} (R0 : _root_.Rel A.El B.El) : Eq (α := _root_.Rel «nilF#0».El (List B.El)) (Relation.Comp (β := List A.El) (@Lang.nilDen «nilF#0» A) (Lang.listRelator.map R0) : «nilF#0».El → List B.El → Prop) (@Lang.nilDen «nilF#0» B : _root_.Rel «nilF#0».El B.arr.El) := calc
        (Relation.Comp (β := A.arr.El) (@Lang.nilDen «nilF#0» A) (Lang.listRelator.map R0) : _root_.Rel «nilF#0».El (List B.El))
        _ = (Relation.Comp (β := A.arr.El) (@Lang.nilDen «nilF#0» A) (@Lang.foldrDen A B.arr (@ran.rel Obj.one B.arr (@Lang.nilDen Obj.one B)) (Core.Rel.rprodMap R0 Eq ≫ Core.Rel.graph fun p => p.1 :: p.2)) : _root_.Rel «nilF#0».El (List B.El)) := by rel_step [] (typeFunctor.rel (A := A) (B := B) R0)
        _ = (Relation.Comp (β := Obj.one.El) ⊤ (@Lang.nilDen Obj.one B) : _root_.Rel «nilF#0».El (List B.El)) := by rel_step [] (foldrNil.rel (B := B.arr) (A := A) («foldrNil#0» := «nilF#0») (@Lang.nilDen Obj.one B) (Core.Rel.rprodMap R0 Eq ≫ Core.Rel.graph fun p => p.1 :: p.2))
        _ = (@Lang.nilDen «nilF#0» B : _root_.Rel «nilF#0».El (List B.El)) := by rel_step [] (topNil.rel («topNil#0» := «nilF#0») («topNil#1» := B))
    theorem foldFusion(e : 1 ⟶ B, f : B×A ⟶ B, e' : 1 ⟶ C, g : C×A ⟶ C, T : B ⟶ C) if e T = e', f T = (T×𝟙) g then ⦇e, f⦈ T = ⦇e', g⦈ by Rel.Lang.Tm.fold_fusion_den  -- Freyd.Alg.relCata_fusion, 02-categories.typ:96
    theorem fmapFusion(f : A ⟶ B, e : 1 ⟶ C, S : C×B ⟶ C) : L(f) ⦇e,S⦈ = ⦇e, (𝟙×f) S⦈ by Rel.Lang.Tm.fmap_fold_den

    up : [A] ⟶ [A] ≜ ⟨drop({(∗,1)}), at(0) τ elems⟩cat
    down : [A] ⟶ [A] ≜ ⟨take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)})⟩cat

    -- the laws of the primitives `up` and `down` are made of: each moves positions only, so `L(S)` passes it
    theorem forkLe(X : A ⟶ B, R : B ⟶ C, T : B ⟶ D) : X ⟨R, T⟩ ⊑ ⟨X R, X T⟩ by Rel.Lang.Tm.comp_pair_le_den
    lean theorem catFork' {C A B : Obj} (R0 : _root_.Rel C.El (List A.El)) (R1 : _root_.Rel C.El (List A.El)) (R2 : _root_.Rel A.El B.El) : Eq (α := _root_.Rel C.El (List B.El)) (Relation.Comp (β := List B.El × List B.El) (Core.Rel.rpair (R0 ≫ Lang.listRelator.map R2) (R1 ≫ Lang.listRelator.map R2)) (Core.Rel.graph fun p => p.1 ++ p.2) : C.El → List B.El → Prop) (Core.Rel.rpair R0 R1 ≫ Relation.Comp (β := List A.El) (Core.Rel.graph fun p => p.1 ++ p.2) (Lang.listRelator.map R2) : C.El → List B.El → Prop) := calc
        (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rpair (R0 ≫ Lang.listRelator.map R2) (R1 ≫ Lang.listRelator.map R2)) (Core.Rel.graph fun p => p.1 ++ p.2) : _root_.Rel C.El (List B.El))
        _ = (Core.Rel.rpair R0 R1 ≫ Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rprodMap (Lang.listRelator.map R2) (Lang.listRelator.map R2)) (Core.Rel.graph fun p => p.1 ++ p.2) : _root_.Rel C.El (List B.El)) := by rel_step [] (pairProdMap.rel (A := C) (B := A.arr) (C := A.arr) (D := B.arr) (E := B.arr) R0 R1 (Lang.listRelator.map R2) (Lang.listRelator.map R2))
        _ = (Core.Rel.rpair R0 R1 ≫ Relation.Comp (β := A.arr.El) (Core.Rel.graph fun p => p.1 ++ p.2) (Lang.listRelator.map R2) : _root_.Rel C.El (List B.El)) := by rel_step [] (catNat.rel (A := A) (B := B) R2)
    theorem headLax(S : A ⟶ B) : L(S) at(0) ⊑ at(0) S by Rel.Lang.Tm.headLax_den
    theorem dropOneLax(S : A ⟶ B) : L(S) drop({(∗,1)}) ⊑ drop({(∗,1)}) L(S) by Rel.Lang.Tm.dropOneLax_den
    theorem dropLastLax(S : A ⟶ B) : L(S) drop({(∗,-1)}) ⊑ drop({(∗,-1)}) L(S) by Rel.Lang.Tm.dropLastLax_den
    theorem takeLastLax(S : A ⟶ B) : L(S) take({(∗,-1)}) ⊑ take({(∗,-1)}) L(S) by Rel.Lang.Tm.takeLastLax_den

    -- `⊑`, not `=`: `L(S)` before a fork splits it only one way
    theorem upLax(S : A ⟶ B) : L(S) up ⊑ up L(S) := calc
      L(S) up
        := ≜ up
      L(S) ⟨drop({(∗,1)}), at(0) τ elems⟩cat
        ⊑ := forkLe(L(S), drop({(∗,1)}), at(0) τ elems)
      ⟨L(S) drop({(∗,1)}), L(S) at(0) τ elems⟩cat
        ⊑ := dropOneLax(S)
      ⟨drop({(∗,1)}) L(S), L(S) at(0) τ elems⟩cat
        ⊑ := headLax(S)
      ⟨drop({(∗,1)}) L(S), at(0) S τ elems⟩cat
        = := tauNat(S)
      ⟨drop({(∗,1)}) L(S), at(0) τ elems L(S)⟩cat
        = := catFork(drop({(∗,1)}), at(0) τ elems, S)
      ⟨drop({(∗,1)}), at(0) τ elems⟩cat L(S)
        := ≜ up
      up L(S)

    lean theorem downLax' {A B : Obj} (R0 : _root_.Rel A.El B.El) : LE.le (α := _root_.Rel (List A.El) (List B.El)) (Relation.Comp (β := List B.El) (Lang.listRelator.map R0) (@down.rel B) : List A.El → List B.El → Prop) (Relation.Comp (β := List A.El) (@down.rel A) (Lang.listRelator.map R0) : List A.El → List B.El → Prop) := calc
        (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0) (@down.rel B) : _root_.Rel (List A.El) (List B.El))
        _ = (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0) (@down.rel B) : _root_.Rel (List A.El) (List B.El)) := by rel_step [down] rfl
        _ ≤ (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rpair (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0) (@take.rel B (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1) ≫ Relation.Comp (β := (B.arr.prod (Obj.atom QAtomicType.i64)).El) (Core.Rel.rpair Eq (Relation.Comp (β := (Obj.atom QAtomicType.i64).El) ⊤ (@Rep.rep (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true))) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true)))).1))) (Lang.atOn B (Obj.atom QAtomicType.i64) ≫ Core.Rel.graph fun a => [a]))) (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0) (@drop.rel B (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1)))) (Core.Rel.graph fun p => p.1 ++ p.2) : _root_.Rel (List A.El) (List B.El)) := by rel_step [down] (forkLe.rel (A := A.arr) (B := B.arr) (C := B.arr) (D := B.arr) (Lang.listRelator.map R0) (@take.rel B (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1) ≫ Relation.Comp (β := (B.arr.prod (Obj.atom QAtomicType.i64)).El) (Core.Rel.rpair Eq (Relation.Comp (β := (Obj.atom QAtomicType.i64).El) ⊤ (@Rep.rep (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true))) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true)))).1))) (Lang.atOn B (Obj.atom QAtomicType.i64) ≫ Core.Rel.graph fun a => [a])) (@drop.rel B (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1)))
        _ ≤ (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rpair (Relation.Comp (β := A.arr.El) (@take.rel A (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1) : _root_.Rel (List A.El) (List A.El)) (Lang.listRelator.map R0 ≫ Relation.Comp (β := (B.arr.prod (Obj.atom QAtomicType.i64)).El) (Core.Rel.rpair Eq (Relation.Comp (β := (Obj.atom QAtomicType.i64).El) ⊤ (@Rep.rep (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true))) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true)))).1))) (Lang.atOn B (Obj.atom QAtomicType.i64) ≫ Core.Rel.graph fun a => [a]) : A.arr.El → B.arr.El → Prop)) (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0) (@drop.rel B (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1)))) (Core.Rel.graph fun p => p.1 ++ p.2) : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (takeLastLax.rel (A := A) (B := B) R0)
        _ ≤ (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rpair (@take.rel A (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1) ≫ Relation.Comp (β := (A.arr.prod (Obj.atom QAtomicType.i64)).El) (Core.Rel.rpair Eq (Relation.Comp (β := (Obj.atom QAtomicType.i64).El) ⊤ (@Rep.rep (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true))) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true)))).1))) (Lang.atOn A (Obj.atom QAtomicType.i64) ≫ R0 ≫ Core.Rel.graph fun a => [a])) (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0) (@drop.rel B (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1)))) (Core.Rel.graph fun p => p.1 ++ p.2) : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (headLax.rel (A := A) (B := B) R0)
        _ = (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rpair (Relation.Comp (β := A.arr.El) (@take.rel A (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1)) (Relation.Comp (β := (A.arr.prod (Obj.atom QAtomicType.i64)).El) (Core.Rel.rpair Eq (Relation.Comp (β := (Obj.atom QAtomicType.i64).El) ⊤ (@Rep.rep (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true))) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true)))).1))) (Lang.atOn A (Obj.atom QAtomicType.i64) ≫ Relation.Comp (β := A.arr.El) (Core.Rel.graph fun a => [a]) (Lang.listRelator.map R0)))) (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0) (@drop.rel B (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1)))) (Core.Rel.graph fun p => p.1 ++ p.2) : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (tauNat.rel (A := A) (B := B) R0)
        _ ≤ (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rpair (Relation.Comp (β := A.arr.El) (@take.rel A (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1)) (Relation.Comp (β := (A.arr.prod (Obj.atom QAtomicType.i64)).El) (Core.Rel.rpair Eq (Relation.Comp (β := (Obj.atom QAtomicType.i64).El) ⊤ (@Rep.rep (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true))) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true)))).1))) (Lang.atOn A (Obj.atom QAtomicType.i64) ≫ Relation.Comp (β := A.arr.El) (Core.Rel.graph fun a => [a]) (Lang.listRelator.map R0)))) (Relation.Comp (β := A.arr.El) (@drop.rel A (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1)) (Lang.listRelator.map R0)) : _root_.Rel A.arr.El (B.arr.El × B.arr.El)) (Core.Rel.graph fun p => p.1 ++ p.2 : _root_.Rel (B.arr.prod B.arr).El B.arr.El) : _root_.Rel (List A.El) (List B.El)) := by rel_step [] (dropLastLax.rel (A := A) (B := B) R0)
        _ = (Relation.Comp (β := A.arr.El) (@down.rel A) (Lang.listRelator.map R0) : _root_.Rel (List A.El) (List B.El)) := by rel_step [down] (catFork' (C := A.arr) (A := A) (B := B) (@take.rel A (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1) ≫ Relation.Comp (β := (A.arr.prod (Obj.atom QAtomicType.i64)).El) (Core.Rel.rpair Eq (Relation.Comp (β := (Obj.atom QAtomicType.i64).El) ⊤ (@Rep.rep (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (Lang.Gen.relV (Obj.atom QAtomicType.i64) (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true))) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [0] (id (Eq.refl true)))).1))) (Lang.atOn A (Obj.atom QAtomicType.i64) ≫ Core.Rel.graph fun a => [a])) (@drop.rel A (@Rep.rep Obj.one (Obj.atom QAtomicType.i64) (Lang.Gen.relV Obj.one (Obj.atom QAtomicType.i64) (USize.ofNat 1) (Lang.Gen.oneV false (USize.ofNat 1)) (Lang.Gen.atom QAtomicType.i64 (USize.ofNat 1) [18446744073709551615] (id (Eq.refl true)))).1)) R0)
        _ = (Relation.Comp (β := A.arr.El) (@down.rel A) (Lang.listRelator.map R0) : _root_.Rel (List A.El) (List B.El)) := by rel_step [down] rfl

    theorem consNat(S : A ⟶ B) : cons L(S) = (S×L(S)) cons := calc
      cons L(S)
        = := typeFunctor(S)
      cons ⦇nil, (S×𝟙)cons⦈ʳ
        = := foldrCons(nil, (S×𝟙)cons)
      (𝟙×⦇nil, (S×𝟙)cons⦈ʳ) (S×𝟙) cons
        = := typeFunctor(S)
      (𝟙×L(S)) (S×𝟙) cons
        = := prodCross(S, L(S))
      (S×L(S)) cons

    -- the second premise of `foldFusion` at `concat`: `cat` is natural, then the two products fuse
    lean theorem catStep' {A B : Obj} (R0 : _root_.Rel A.El B.El) : Eq (α := _root_.Rel (List A.El × List A.El) (List B.El)) (Relation.Comp (β := List A.El) (Core.Rel.graph fun p => p.1 ++ p.2) (Lang.listRelator.map R0) : List A.El × List A.El → List B.El → Prop) (Relation.Comp (β := List B.El × List A.El) (Core.Rel.rprodMap (Lang.listRelator.map R0) Eq : _root_.Rel (List A.El × List A.El) (List B.El × List A.El)) (Relation.Comp (β := List B.El × List B.El) (Core.Rel.rprodMap Eq (Lang.listRelator.map R0)) (Core.Rel.graph fun p => p.1 ++ p.2) : List B.El × List A.El → List B.El → Prop) : List A.El × List A.El → List B.El → Prop) := calc
        (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun p => p.1 ++ p.2) (Lang.listRelator.map R0) : _root_.Rel (List A.El × List A.El) (List B.El))
        _ = (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rprodMap (Lang.listRelator.map R0) (Lang.listRelator.map R0)) (Core.Rel.graph fun p => p.1 ++ p.2) : _root_.Rel (List A.El × List A.El) (List B.El)) := by rel_step [] (catNat.rel (A := A) (B := B) R0)
        _ = (Relation.Comp (β := (B.arr.prod A.arr).El) (Core.Rel.rprodMap (Lang.listRelator.map R0) Eq : _root_.Rel (A.arr.El × A.arr.El) (B.arr.El × A.arr.El)) (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rprodMap Eq (Lang.listRelator.map R0)) (Core.Rel.graph fun p => p.1 ++ p.2) : (B.arr.prod A.arr).El → B.arr.El → Prop) : _root_.Rel (List A.El × List A.El) (List B.El)) := by rel_step [] (prodCrossR' (C := A.arr) (E := B.arr) (D := A.arr) (G := B.arr) (Lang.listRelator.map R0) (Lang.listRelator.map R0))

    lean theorem concatNat' {A B : Obj} (R0 : _root_.Rel A.El B.El) : Eq (α := _root_.Rel (List (List A.El)) (List B.El)) (Relation.Comp (β := List A.El) (Core.Rel.graph fun xss => xss.flatten) (Lang.listRelator.map R0) : List (List A.El) → List B.El → Prop) (Relation.Comp (β := List (List B.El)) (Lang.listRelator.map (Lang.listRelator.map R0)) (Core.Rel.graph fun xss => xss.flatten) : List (List A.El) → List B.El → Prop) := calc
        (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun xss => List.flatten xss) (Lang.listRelator.map R0) : _root_.Rel (List (List A.El)) (List B.El))
        _ = (Relation.Comp (β := A.arr.El) (@Lang.foldDen A.arr A.arr (@ran.rel Obj.one A.arr (@Lang.nilDen Obj.one A)) (Core.Rel.graph fun p => p.1 ++ p.2)) (Lang.listRelator.map R0) : _root_.Rel (List (List A.El)) (List B.El)) := by rel_step [] (concatFold.rel («concatFold#0» := A))
        _ = (@Lang.foldDen A.arr B.arr (@ran.rel Obj.one B.arr (@Lang.nilDen Obj.one B)) (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rprodMap Eq (Lang.listRelator.map R0)) (Core.Rel.graph fun p => p.1 ++ p.2)) : _root_.Rel (List (List A.El)) (List B.El)) := by rel_step [] (foldFusion.rel (B := A.arr) (A := A.arr) (C := B.arr) (@Lang.nilDen Obj.one A) (Core.Rel.graph fun p => p.1 ++ p.2) (@Lang.nilDen Obj.one B) (Relation.Comp (β := (B.arr.prod B.arr).El) (Core.Rel.rprodMap Eq (Lang.listRelator.map R0)) (Core.Rel.graph fun p => p.1 ++ p.2)) (Lang.listRelator.map R0) (by rel_step [] (nilF' (A := A) (B := B) («nilF#0» := Obj.one) R0)) (by rel_step [] (catStep' (A := A) (B := B) R0)))
        _ = (Relation.Comp (β := B.arr.arr.El) (Lang.listRelator.map (Lang.listRelator.map R0)) (@Lang.foldDen B.arr B.arr (@ran.rel Obj.one B.arr (@Lang.nilDen Obj.one B)) (Core.Rel.graph fun p => p.1 ++ p.2)) : _root_.Rel (List (List A.El)) (List B.El)) := by rel_step [] (fmapFusion.rel (A := A.arr) (B := B.arr) (C := B.arr) (Lang.listRelator.map R0) (@Lang.nilDen Obj.one B) (Core.Rel.graph fun p => p.1 ++ p.2))
        _ = (Relation.Comp (β := B.arr.arr.El) (Lang.listRelator.map (Lang.listRelator.map R0)) (Core.Rel.graph fun xss => List.flatten xss) : _root_.Rel (List (List A.El)) (List B.El)) := by rel_step [] (concatFold.rel («concatFold#0» := B))

    /- The non-empty list `L⁺(A) = μ(F(A))`, its constructor `al = [τ, cons]` and its relator: the laws CylinderList
       cites (B&dM p.179-183). -/
    obj F(A, X) = A + (A×X)                       -- `A` alone, or `A` in front of the rest
    obj L⁺(A) = μ(F(A))
    al : F(A, L⁺ A) ⟶ L⁺ A ≜ α(F(A,L⁺(A)), L⁺(A))
    L⁺(R : A ⟶ B) : L⁺ A ⟶ L⁺ B ≜ toList L(R) toNonEmpty

    cata(h : A + (A×B) ⟶ B) : L⁺ A ⟶ B ≜ toList fold1(inl h, inr h)    -- `⦇h⦈` as a fold over `L⁺` elaborates

    theorem toListToNonEmpty : toList toNonEmpty = 𝟙 by Rel.Lang.toList_toNonEmpty_den
    theorem toNonEmptyToList : toNonEmpty toList = nonEmpty by Rel.Lang.toNonEmpty_toList_den
    -- `L(R)` keeps the length, so it passes `nonEmpty`
    theorem fmapNonEmpty(R : A ⟶ B) : L(R) nonEmpty = nonEmpty L(R) by Rel.Lang.Tm.fmapNonEmpty_den
    lean theorem toListNonEmpty' {«toListNonEmpty#0» : Obj}  : Eq (α := _root_.Rel { l : List «toListNonEmpty#0».El // l ≠ [] } (List «toListNonEmpty#0».El)) (Relation.Comp (β := List «toListNonEmpty#0».El) (@Lang.toListDen «toListNonEmpty#0») (@nonEmpty.rel «toListNonEmpty#0»)) (@Lang.toListDen «toListNonEmpty#0») := calc
        (Relation.Comp (β := «toListNonEmpty#0».arr.El) (@Lang.toListDen «toListNonEmpty#0») (@nonEmpty.rel «toListNonEmpty#0») : _root_.Rel { l : List «toListNonEmpty#0».El // l ≠ [] } (List «toListNonEmpty#0».El))
        _ = (Relation.Comp (β := «toListNonEmpty#0».arr.El) (@Lang.toListDen «toListNonEmpty#0») (Relation.Comp (β := «toListNonEmpty#0».nonEmpty.El) (@Lang.toListDen «toListNonEmpty#0»)° (@Lang.toListDen «toListNonEmpty#0»)) : _root_.Rel { l : List «toListNonEmpty#0».El // l ≠ [] } (List «toListNonEmpty#0».El)) := by rel_step [] (toNonEmptyToList.rel («toNonEmptyToList#0» := «toListNonEmpty#0»))
        _ = (@Lang.toListDen «toListNonEmpty#0» : _root_.Rel { l : List «toListNonEmpty#0».El // l ≠ [] } (List «toListNonEmpty#0».El)) := by rel_step [] (toListToNonEmpty.rel («toListToNonEmpty#0» := «toListNonEmpty#0»))
        _ = (@Lang.toListDen «toListNonEmpty#0» : _root_.Rel { l : List «toListNonEmpty#0».El // l ≠ [] } (List «toListNonEmpty#0».El)) := by rel_step [«L⁺»] rfl
    lean theorem lplusToList' {A B : Obj} (R0 : _root_.Rel A.El B.El) : Eq (α := _root_.Rel { l : List A.El // l ≠ [] } (List B.El)) (Relation.Comp (β := { l : List B.El // l ≠ [] }) (@«L⁺».rel A B R0) (@Lang.toListDen B) : { l : List A.El // l ≠ [] } → List B.El → Prop) (Relation.Comp (β := List A.El) (@Lang.toListDen A) (Lang.listRelator.map R0) : { l : List A.El // l ≠ [] } → List B.El → Prop) := calc
        (Relation.Comp (β := B.nonEmpty.El) (@«L⁺».rel A B R0) (@Lang.toListDen B) : _root_.Rel { l : List A.El // l ≠ [] } (List B.El))
        _ = (Relation.Comp (β := B.nonEmpty.El) (@«L⁺».rel A B R0) (@Lang.toListDen B) : _root_.Rel { l : List A.El // l ≠ [] } (List B.El)) := by rel_step [«L⁺»] rfl
        _ = (Relation.Comp (β := A.arr.El) (@Lang.toListDen A : _root_.Rel A.nonEmpty.El A.arr.El) (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0) (@nonEmpty.rel B) : A.arr.El → B.arr.El → Prop) : _root_.Rel { l : List A.El // l ≠ [] } (List B.El)) := by rel_step [«L⁺»] (toNonEmptyToList.rel («toNonEmptyToList#0» := B))
        _ = (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (Relation.Comp (β := A.arr.El) (@nonEmpty.rel A) (Lang.listRelator.map R0)) : _root_.Rel { l : List A.El // l ≠ [] } (List B.El)) := by rel_step [] (fmapNonEmpty.rel (A := A) (B := B) R0)
        _ = (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (Lang.listRelator.map R0) : _root_.Rel { l : List A.El // l ≠ [] } (List B.El)) := by rel_step [] (toListNonEmpty' («toListNonEmpty#0» := A))

    -- the relator laws of `L⁺` (AOP §5.1), from `L`'s through `toList` and `toNonEmpty`
    lean theorem lplusId' {«lplusId#0» : Obj}  : Eq (α := _root_.Rel { l : List «lplusId#0».El // l ≠ [] } { l : List «lplusId#0».El // l ≠ [] }) (@«L⁺».rel «lplusId#0» «lplusId#0» Eq) Eq := calc
        (@«L⁺».rel «lplusId#0» «lplusId#0» Eq : _root_.Rel { l : List «lplusId#0».El // l ≠ [] } { l : List «lplusId#0».El // l ≠ [] })
        _ = (@«L⁺».rel «lplusId#0» «lplusId#0» Eq : _root_.Rel { l : List «lplusId#0».El // l ≠ [] } { l : List «lplusId#0».El // l ≠ [] }) := by rel_step [«L⁺»] rfl
        _ = (Relation.Comp (β := «lplusId#0».arr.El) (@Lang.toListDen «lplusId#0») (@Lang.toListDen «lplusId#0»)° : _root_.Rel { l : List «lplusId#0».El // l ≠ [] } { l : List «lplusId#0».El // l ≠ [] }) := by rel_step [«L⁺»] (Lid.rel («Lid#0» := «lplusId#0»))
        _ = (Relation.Comp (β := «lplusId#0».arr.El) (@Lang.toListDen «lplusId#0») (@Lang.toListDen «lplusId#0»)° : _root_.Rel { l : List «lplusId#0».El // l ≠ [] } { l : List «lplusId#0».El // l ≠ [] }) := by rel_step [«L⁺»] rfl
        _ = (Eq : _root_.Rel { l : List «lplusId#0».El // l ≠ [] } { l : List «lplusId#0».El // l ≠ [] }) := by rel_step [] (toListToNonEmpty.rel («toListToNonEmpty#0» := «lplusId#0»))
    lean theorem lplusComp' {A B C : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel B.El C.El) : Eq (α := _root_.Rel { l : List A.El // l ≠ [] } { l : List C.El // l ≠ [] }) (@«L⁺».rel A C (R0 ≫ R1)) (Relation.Comp (β := { l : List B.El // l ≠ [] }) (@«L⁺».rel A B R0) (@«L⁺».rel B C R1)) := calc
        (@«L⁺».rel A C (R0 ≫ R1) : _root_.Rel { l : List A.El // l ≠ [] } { l : List C.El // l ≠ [] })
        _ = (@«L⁺».rel A C (R0 ≫ R1) : _root_.Rel { l : List A.El // l ≠ [] } { l : List C.El // l ≠ [] }) := by rel_step [«L⁺»] rfl
        _ = (Relation.Comp (β := A.arr.El) (@Lang.toListDen A : _root_.Rel A.nonEmpty.El A.arr.El) (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0 : _root_.Rel (Lang.listRelator.F A.El) (Lang.listRelator.F B.El)) (Relation.Comp (β := C.arr.El) (Lang.listRelator.map R1) (@Lang.toListDen C)°) : A.arr.El → C.nonEmpty.El → Prop) : _root_.Rel { l : List A.El // l ≠ [] } { l : List C.El // l ≠ [] }) := by rel_step [«L⁺»] (Fcomp.rel (C := A) (D := B) (E := C) R0 R1)
        _ = (Relation.Comp (β := B.nonEmpty.El) (@«L⁺».rel A B R0) (@«L⁺».rel B C R1) : _root_.Rel { l : List A.El // l ≠ [] } { l : List C.El // l ≠ [] }) := by rel_step [«L⁺»] (lplusToList' (A := A) (B := B) R0)
        _ = (Relation.Comp (β := B.nonEmpty.El) (@«L⁺».rel A B R0) (@«L⁺».rel B C R1) : _root_.Rel { l : List A.El // l ≠ [] } { l : List C.El // l ≠ [] }) := by rel_step [«L⁺»] rfl
    lean theorem lplusMono' {A B : Obj} (R0 : _root_.Rel A.El B.El) (R1 : _root_.Rel A.El B.El) (h1 : R0 ≤ R1) : LE.le (α := _root_.Rel { l : List A.El // l ≠ [] } { l : List B.El // l ≠ [] }) (@«L⁺».rel A B R0) (@«L⁺».rel A B R1) := calc
        (@«L⁺».rel A B R0 : _root_.Rel { l : List A.El // l ≠ [] } { l : List B.El // l ≠ [] })
        _ = (@«L⁺».rel A B R0 : _root_.Rel { l : List A.El // l ≠ [] } { l : List B.El // l ≠ [] }) := by rel_step [«L⁺»] rfl
        _ ≤ (@«L⁺».rel A B R1 : _root_.Rel { l : List A.El // l ≠ [] } { l : List B.El // l ≠ [] }) := by rel_step [«L⁺»] (Lmono.rel (A := A) (B := B) R0 R1 (by rel_step [] h1))
        _ = (@«L⁺».rel A B R1 : _root_.Rel { l : List A.El // l ≠ [] } { l : List B.El // l ≠ [] }) := by rel_step [«L⁺»] rfl
    lean theorem lplusConv' {A B : Obj} (R0 : _root_.Rel A.El B.El) : Eq (α := _root_.Rel { l : List B.El // l ≠ [] } { l : List A.El // l ≠ [] }) (@«L⁺».rel B A R0°) (Relation.Comp (β := List B.El) (@Lang.toListDen B : _root_.Rel B.nonEmpty.El B.arr.El) (Relation.Comp (β := List A.El) (Lang.listRelator.map R0)° (@Lang.toListDen A)° : List B.El → { l : List A.El // l ≠ [] } → Prop)) := calc
        (@«L⁺».rel B A R0° : _root_.Rel { l : List B.El // l ≠ [] } { l : List A.El // l ≠ [] })
        _ = (@«L⁺».rel B A R0° : _root_.Rel { l : List B.El // l ≠ [] } { l : List A.El // l ≠ [] }) := by rel_step [«L⁺»] rfl
        _ = (Relation.Comp (β := B.arr.El) (@Lang.toListDen B : _root_.Rel B.nonEmpty.El B.arr.El) (Relation.Comp (β := A.arr.El) (Lang.listRelator.map R0)° (@Lang.toListDen A)° : B.arr.El → A.nonEmpty.El → Prop) : _root_.Rel { l : List B.El // l ≠ [] } { l : List A.El // l ≠ [] }) := by rel_step [«L⁺»] (Lconv.rel (A := A) (B := B) R0)
        _ = (Relation.Comp (β := B.arr.El) (@Lang.toListDen B : _root_.Rel B.nonEmpty.El B.arr.El) (Relation.Comp (β := A.arr.El) (Lang.listRelator.map R0)° (@Lang.toListDen A)° : B.arr.El → A.nonEmpty.El → Prop) : _root_.Rel { l : List B.El // l ≠ [] } { l : List A.El // l ≠ [] }) := by rel_step [«L⁺»] rfl

    -- Lambek: `al` is an isomorphism, `al°` its inverse
    theorem alConvAl : al° al = 𝟙 by Rel.Lang.alConvAl_den
    theorem alAlConv : al al° = 𝟙 by Rel.Lang.alAlConv_den
    -- `al` read on the arrays: the singleton, or the head in front of the tail
    theorem alBridge : al toList = [τ elems, (𝟙×toList) cons] by Rel.Lang.alBridge_den

    -- `pairProdMap` is aopA5_2's; aopA5_3's `juncComp` is restated, its program being red
    theorem juncComp(R : A ⟶ G, S : B ⟶ G, T : G ⟶ H) : [R, S] T = [R T, S T] by Rel.Lang.Tm.junc_comp_den
    theorem inlJunc(Z : A ⟶ G, U : B ⟶ G) : inl [Z, U] = Z by Rel.Lang.Tm.gFnInl_den
    theorem inrJunc(Z : A ⟶ G, U : B ⟶ G) : inr [Z, U] = U by Rel.Lang.Tm.gInr_den
    lean theorem prodComp' {C D E «prodComp#0» : Obj} (R0 : _root_.Rel C.El D.El) (R1 : _root_.Rel D.El E.El) : Eq (α := _root_.Rel («prodComp#0».El × C.El) («prodComp#0».El × E.El)) (Core.Rel.rprodMap Eq R0 ≫ Core.Rel.rprodMap Eq R1) (Core.Rel.rprodMap Eq (R0 ≫ R1)) := calc
        (Core.Rel.rprodMap Eq R0 ≫ Core.Rel.rprodMap Eq R1 : _root_.Rel («prodComp#0».El × C.El) («prodComp#0».El × E.El))
        _ = (Core.Rel.rprodMap Eq (R0 ≫ R1) : _root_.Rel («prodComp#0».El × C.El) («prodComp#0».El × E.El)) := by rel_step [] (pairProdMap.rel (A := «prodComp#0».prod C) (B := «prodComp#0») (C := D) (D := «prodComp#0») (E := E) (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ R0) (Eq) R1)

    -- cancellation: `al ⦇h⦈ = F(𝟙, ⦇h⦈) h`, `fold1`'s two equations read through the bridge
    lean theorem foldCancel' {A B : Obj} (R0 : _root_.Rel (A.El ⊕ A.El × B.El) B.El) : Eq (α := _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) (Relation.Comp (β := { l : List A.El // l ≠ [] }) (@al.rel A) (Relation.Comp (β := List A.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)))) (Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq (Relation.Comp (β := List A.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) ≫ Core.Rel.inr) ≫ R0) := calc
        (Relation.Comp (β := A.nonEmpty.El) (@al.rel A) (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El)
        _ = (Relation.Comp (β := A.nonEmpty.El) (@al.rel A) (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [cata] rfl
        _ = (Relation.Comp (β := A.arr.El) (Core.Rel.junc (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Core.Rel.graph fun p => p.1 :: p.2))) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [] (alBridge.rel («alBridge#0» := A))
        _ = (Core.Rel.junc (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun a => [a]) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun p => p.1 :: p.2) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)))) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [] (juncComp.rel (A := A) (G := A.arr) (B := A.prod A.nonEmpty) (H := B) (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Core.Rel.graph fun p => p.1 :: p.2)) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)))
        _ = (Core.Rel.junc (Core.Rel.inl ≫ R0) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun p => p.1 :: p.2) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)))) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [] (fold1Tau.rel (A := A) (B := B) (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))
        _ = (Core.Rel.junc (Core.Rel.inl ≫ R0) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@nonEmpty.rel A))) (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun p => p.1 :: p.2) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)))) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [] (toListNonEmpty' («toListNonEmpty#0» := A))
        _ = (Core.Rel.junc (Core.Rel.inl ≫ R0) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@nonEmpty.rel A)) (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun p => p.1 :: p.2) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))))) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [] (prodComp' (C := A.nonEmpty) (D := A.arr) (E := A.arr) («prodComp#0» := A) (@Lang.toListDen A) (@nonEmpty.rel A))
        _ = (Core.Rel.junc (Core.Rel.inl ≫ R0) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Core.Rel.rprodMap Eq (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)) ≫ Core.Rel.inr ≫ R0)) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [] (fold1Cons.rel (A := A) (B := B) (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))
        _ = (Core.Rel.junc (Core.Rel.inl ≫ R0) (Core.Rel.rprodMap Eq (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) ≫ Core.Rel.inr ≫ R0) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [] (prodComp' (C := A.nonEmpty) (D := A.arr) (E := B) («prodComp#0» := A) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)))
        _ = (Core.Rel.junc (Core.Rel.inl ≫ R0) (Core.Rel.rprodMap Eq (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) ≫ Core.Rel.inr ≫ R0) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [cata] rfl
        _ = (Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) ≫ Core.Rel.inr) ≫ R0 : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [] (juncComp.rel (A := A) (G := A.sum (A.prod B)) (B := A.prod A.nonEmpty) (H := B) (Core.Rel.inl) (Core.Rel.rprodMap Eq (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) ≫ Core.Rel.inr) R0)
        _ = (Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) ≫ Core.Rel.inr) ≫ R0 : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) := by rel_step [cata] rfl

    -- the universal property: `al X = F(𝟙, X) h` is `fold1UP`'s equation of `toNonEmpty X`, split by `alSplit`
    lean theorem alSolve' {A B : Obj} (R0 : _root_.Rel { l : List A.El // l ≠ [] } B.El) (R1 : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) (h1 : @al.rel A ≫ R0 = R1) : R0 = (@al.rel A)° ≫ R1 := calc
        (R0 : _root_.Rel { l : List A.El // l ≠ [] } B.El)
        _ = (R0 : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [al] rfl
        _ = (Relation.Comp (β := (A.sum (A.prod A.nonEmpty)).El) (@al.rel A)° (@al.rel A ≫ R0) : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [al] (alConvAl.rel («alConvAl#0» := A))
        _ = ((@al.rel A)° ≫ R1 : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [] h1
    theorem juncRecipJunc(U : A ⟶ D, V : B ⟶ D, R : A ⟶ C, S : B ⟶ C) : [U, V]° [R, S] = (U° R) ∪ (V° S) by Rel.Lang.Tm.junc_recip_junc_den
    -- `al°` read on the arrays: `alBridge` cited under `°`
    lean theorem alSplit' {A B : Obj} (R0 : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) B.El) : Eq (α := _root_.Rel (List A.El) B.El) (Relation.Comp (β := { l : List A.El // l ≠ [] }) (@Lang.toListDen A)° ((@al.rel A)° ≫ R0)) ((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ≫ R0 ⊔ Relation.Comp (β := A.El × List A.El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq (@Lang.toListDen A)° ≫ Core.Rel.inr ≫ R0)) := calc
        (Relation.Comp (β := A.nonEmpty.El) (@Lang.toListDen A)° ((@al.rel A)° ≫ R0) : _root_.Rel (List A.El) B.El)
        _ = (((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ⊔ Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq (@Lang.toListDen A)° ≫ Core.Rel.inr)) ≫ R0 : _root_.Rel (List A.El) B.El) := by rel_step [] (alBridge.rel («alBridge#0» := A))
        _ = (((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ⊔ Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq (@Lang.toListDen A)° ≫ Core.Rel.inr)) ≫ Core.Rel.junc (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0) : _root_.Rel (List A.El) B.El) := by rel_step [] (juncComp.rel (A := A) (G := A.sum (A.prod A.nonEmpty)) (B := A.prod A.nonEmpty) (H := B) (Core.Rel.inl) (Core.Rel.inr) R0)
        _ = ((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ≫ R0 ⊔ Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq (@Lang.toListDen A)° ≫ Core.Rel.inr ≫ R0) : _root_.Rel (List A.El) B.El) := by rel_step [] (juncRecipJunc.rel (A := A) (D := A.arr) (B := A.prod A.nonEmpty) (C := B) (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Core.Rel.graph fun p => p.1 :: p.2)) (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))
    lean theorem upPremise' {A B : Obj} (R0 : _root_.Rel (A.El ⊕ A.El × B.El) B.El) (R1 : _root_.Rel { l : List A.El // l ≠ [] } B.El) (h1 : @al.rel A ≫ R1 = Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr) ≫ R0) : Eq (α := _root_.Rel (List A.El) B.El) ((@Lang.toListDen A)° ≫ R1) ((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ≫ R0 ⊔ Relation.Comp (β := A.El × List A.El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq ((@Lang.toListDen A)° ≫ R1) ≫ Core.Rel.inr ≫ R0)) := calc
        ((@Lang.toListDen A)° ≫ R1 : _root_.Rel (List A.El) B.El)
        _ = (Relation.Comp (β := A.nonEmpty.El) (@Lang.toListDen A)° ((@al.rel A)° ≫ Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr) ≫ R0) : _root_.Rel (List A.El) B.El) := by rel_step [] (alSolve' (A := A) (B := B) R1 (Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr) ≫ R0) (by rel_step [] h1))
        _ = ((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ≫ Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr) ≫ R0 ⊔ Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq (@Lang.toListDen A)° ≫ Core.Rel.inr ≫ Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr) ≫ R0) : _root_.Rel (List A.El) B.El) := by rel_step [] (alSplit' (A := A) (B := B) (Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr) ≫ R0))
        _ = ((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ≫ R0 ⊔ Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq (@Lang.toListDen A)° ≫ Core.Rel.inr ≫ Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr) ≫ R0) : _root_.Rel (List A.El) B.El) := by rel_step [] (inlJunc.rel (A := A) (G := A.sum (A.prod B)) (B := A.prod A.nonEmpty) (Core.Rel.inl) (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr))
        _ = ((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ≫ R0 ⊔ Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq (@Lang.toListDen A)° ≫ Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr ≫ R0) : _root_.Rel (List A.El) B.El) := by rel_step [] (inrJunc.rel (A := A) (G := A.sum (A.prod B)) (B := A.prod A.nonEmpty) (Core.Rel.inl) (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr))
        _ = ((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ≫ R0 ⊔ Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq ((@Lang.toListDen A)° ≫ R1) ≫ Core.Rel.inr ≫ R0) : _root_.Rel (List A.El) B.El) := by rel_step [] (prodComp' (C := A.arr) (D := A.nonEmpty) (E := B) («prodComp#0» := A) ((@Lang.toListDen A)°) R1)
        _ = ((Core.Rel.graph fun a => [a])° ≫ Core.Rel.inl ≫ R0 ⊔ Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.graph fun p => p.1 :: p.2)° (Core.Rel.rprodMap Eq ((@Lang.toListDen A)° ≫ R1) ≫ Core.Rel.inr ≫ R0) : _root_.Rel (List A.El) B.El) := by rel_step [cata] rfl
    lean theorem foldUP' {A B : Obj} (R0 : _root_.Rel (A.El ⊕ A.El × B.El) B.El) (R1 : _root_.Rel { l : List A.El // l ≠ [] } B.El) (h1 : @al.rel A ≫ R1 = Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq R1 ≫ Core.Rel.inr) ≫ R0) : R1 = Relation.Comp (β := List A.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)) := calc
        (R1 : _root_.Rel { l : List A.El // l ≠ [] } B.El)
        _ = (R1 : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [cata] rfl
        _ = (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) ((@Lang.toListDen A)° ≫ R1) : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [] (toListToNonEmpty.rel («toListToNonEmpty#0» := A))
        _ = (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)) : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [] (fold1UP.rel (A := A) (B := B) (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0) ((@Lang.toListDen A)° ≫ R1) (by rel_step [] (upPremise' (A := A) (B := B) R0 R1 (by rel_step [] h1))))
        _ = (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)) : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [cata] rfl

    -- reflection: `⦇al⦈ = 𝟙`, the universal property at `X = 𝟙`
    lean theorem alId' {«alId#0» : Obj}  : Eq (α := _root_.Rel («alId#0».El ⊕ «alId#0».El × { l : List «alId#0».El // l ≠ [] }) { l : List «alId#0».El // l ≠ [] }) (@al.rel «alId#0») (@al.rel «alId#0») := calc
        (@al.rel «alId#0» : _root_.Rel («alId#0».El ⊕ «alId#0».El × { l : List «alId#0».El // l ≠ [] }) { l : List «alId#0».El // l ≠ [] })
        _ = (@al.rel «alId#0» : _root_.Rel («alId#0».El ⊕ «alId#0».El × { l : List «alId#0».El // l ≠ [] }) { l : List «alId#0».El // l ≠ [] }) := by rel_step [al] rfl
    lean theorem foldReflect' {«foldReflect#0» : Obj}  : Eq (α := _root_.Rel { l : List «foldReflect#0».El // l ≠ [] } { l : List «foldReflect#0».El // l ≠ [] }) (Relation.Comp (β := List «foldReflect#0».El) (@Lang.toListDen «foldReflect#0») (@fold1.rel «foldReflect#0» «foldReflect#0».nonEmpty (Relation.Comp (β := «foldReflect#0».El ⊕ «foldReflect#0».El × { l : List «foldReflect#0».El // l ≠ [] }) Core.Rel.inl (@al.rel «foldReflect#0»)) (Relation.Comp (β := «foldReflect#0».El ⊕ «foldReflect#0».El × { l : List «foldReflect#0».El // l ≠ [] }) Core.Rel.inr (@al.rel «foldReflect#0»)))) Eq := calc
        (Relation.Comp (β := «foldReflect#0».arr.El) (@Lang.toListDen «foldReflect#0») (@fold1.rel «foldReflect#0» «foldReflect#0».nonEmpty (Relation.Comp (β := («foldReflect#0».sum («foldReflect#0».prod «foldReflect#0».nonEmpty)).El) Core.Rel.inl (@al.rel «foldReflect#0»)) (Relation.Comp (β := («foldReflect#0».sum («foldReflect#0».prod «foldReflect#0».nonEmpty)).El) Core.Rel.inr (@al.rel «foldReflect#0»))) : _root_.Rel { l : List «foldReflect#0».El // l ≠ [] } { l : List «foldReflect#0».El // l ≠ [] })
        _ = (Eq : _root_.Rel { l : List «foldReflect#0».El // l ≠ [] } { l : List «foldReflect#0».El // l ≠ [] }) := by rel_step [] (foldUP' (A := «foldReflect#0») (B := «foldReflect#0».nonEmpty) (@al.rel «foldReflect#0») (Eq) (by rel_step [] (alId' («alId#0» := «foldReflect#0»))))

    -- lax fusion (B&dM p.183): `F(𝟙,T) h ⊑ k T ⟹ ⦇h⦈ ⊑ ⦇k⦈ T`, `nonEmptyLaxFold_den` behind `toList`
    theorem nonEmptyLaxF(h : A + (A×B) ⟶ B, k : A + (A×D) ⟶ D, T : D ⟶ B) if F(𝟙, T) h ⊑ k T then fold1(inl h, inr h) ⊑ fold1(inl k, inr k) T by Rel.Lang.Tm.nonEmptyLaxFold_den
    lean theorem foldLax' {A B D : Obj} (R0 : _root_.Rel (A.El ⊕ A.El × B.El) B.El) (R1 : _root_.Rel (A.El ⊕ A.El × D.El) D.El) (R2 : _root_.Rel D.El B.El) (h1 : Core.Rel.junc Core.Rel.inl (Core.Rel.rprodMap Eq R2 ≫ Core.Rel.inr) ≫ R0 ≤ R1 ≫ R2) : LE.le (α := _root_.Rel { l : List A.El // l ≠ [] } B.El) (Relation.Comp (β := List A.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0))) (Relation.Comp (β := List A.El) (@Lang.toListDen A) (@fold1.rel A D (Core.Rel.inl ≫ R1) (Core.Rel.inr ≫ R1) ≫ R2)) := calc
        (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)) : _root_.Rel { l : List A.El // l ≠ [] } B.El)
        _ = (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A B (Core.Rel.inl ≫ R0) (Core.Rel.inr ≫ R0)) : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [cata] rfl
        _ ≤ (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A D (Core.Rel.inl ≫ R1) (Core.Rel.inr ≫ R1) ≫ R2) : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [] (nonEmptyLaxF.rel (A := A) (B := B) (D := D) R0 R1 R2 (by rel_step [] h1))
        _ = (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (@fold1.rel A D (Core.Rel.inl ≫ R1) (Core.Rel.inr ≫ R1) ≫ R2) : _root_.Rel { l : List A.El // l ≠ [] } B.El) := by rel_step [cata] rfl

    -- naturality of `al`: the singleton and `cons` are natural, and `L⁺(R)` is `L(R)` on the arrays
    lean theorem alNat' {A B : Obj} (R0 : _root_.Rel A.El B.El) : Eq (α := _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) (Relation.Comp (β := B.El ⊕ B.El × { l : List B.El // l ≠ [] }) (@«⊕».rel A B (A.prod A.nonEmpty) (B.prod B.nonEmpty) R0 (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0))) (@al.rel B)) (Relation.Comp (β := { l : List A.El // l ≠ [] }) (@al.rel A) (@«L⁺».rel A B R0)) := calc
        (Relation.Comp (β := (B.sum (B.prod B.nonEmpty)).El) (@«⊕».rel A B (A.prod A.nonEmpty) (B.prod B.nonEmpty) R0 (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0))) (@al.rel B) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] })
        _ = (Relation.Comp (β := (B.sum (B.prod B.nonEmpty)).El) (@«⊕».rel A B (A.prod A.nonEmpty) (B.prod B.nonEmpty) R0 (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0))) (@al.rel B) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [al] rfl
        _ = (Relation.Comp (β := (B.sum (B.prod B.nonEmpty)).El) (@«⊕».rel A B (A.prod A.nonEmpty) (B.prod B.nonEmpty) R0 (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0))) (Relation.Comp (β := B.nonEmpty.El) (@al.rel B) (Relation.Comp (β := B.arr.El) (@Lang.toListDen B) (@Lang.toListDen B)°)) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [«⊕», «L⁺», al] (toListToNonEmpty.rel («toListToNonEmpty#0» := B))
        _ = (Relation.Comp (β := (B.sum (B.prod B.nonEmpty)).El) (@«⊕».rel A B (A.prod A.nonEmpty) (B.prod B.nonEmpty) R0 (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0))) (Relation.Comp (β := B.arr.El) (Core.Rel.junc (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2))) (@Lang.toListDen B)°) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [«⊕», «L⁺», al] (alBridge.rel («alBridge#0» := B))
        _ = (Relation.Comp (β := (B.sum (B.prod B.nonEmpty)).El) (@«⊕».rel A B (A.prod A.nonEmpty) (B.prod B.nonEmpty) R0 (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0))) (Relation.Comp (β := B.arr.El) (Core.Rel.junc (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2))) (@Lang.toListDen B)°) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [al, «⊕»] rfl
        _ = (Relation.Comp (β := B.arr.El) (Core.Rel.junc (R0 ≫ Relation.Comp (β := (B.sum (B.prod B.nonEmpty)).El) Core.Rel.inl (Core.Rel.junc (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2)))) (Relation.Comp (β := (B.prod B.nonEmpty).El) (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0)) (Relation.Comp (β := (B.sum (B.prod B.nonEmpty)).El) Core.Rel.inr (Core.Rel.junc (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2)))))) (@Lang.toListDen B)° : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [«⊕»] (juncComp.rel (A := A) (G := B.sum (B.prod B.nonEmpty)) (B := A.prod A.nonEmpty) (H := B.arr) (R0 ≫ Core.Rel.inl) (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0) ≫ Core.Rel.inr) (Core.Rel.junc (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2))))
        _ = (Relation.Comp (β := B.arr.El) (Core.Rel.junc (R0 ≫ Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.nonEmpty).El) (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0)) (Relation.Comp (β := (B.sum (B.prod B.nonEmpty)).El) Core.Rel.inr (Core.Rel.junc (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2)))))) (@Lang.toListDen B)° : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [«L⁺»] (inlJunc.rel (A := B) (G := B.arr) (B := B.prod B.nonEmpty) (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2)))
        _ = (Relation.Comp (β := B.arr.El) (Core.Rel.junc (R0 ≫ Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.nonEmpty).El) (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0)) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2)))) (@Lang.toListDen B)° : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [«L⁺»] (inrJunc.rel (A := B) (G := B.arr) (B := B.prod B.nonEmpty) (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2)))
        _ = (Relation.Comp (β := B.arr.El) (Core.Rel.junc (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun a => [a]) (Lang.listRelator.map R0)) (Relation.Comp (β := (B.prod B.nonEmpty).El) (Core.Rel.rprodMap R0 (@«L⁺».rel A B R0)) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen B)) (Core.Rel.graph fun p => p.1 :: p.2))) : _root_.Rel (A.El ⊕ (A.prod A.nonEmpty).El) B.arr.El) ((@Lang.toListDen B)° : B.arr.El → B.nonEmpty.El → Prop) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [«L⁺»] (tauNat.rel (A := A) (B := B) R0)
        _ = (Relation.Comp (β := B.arr.El) (Core.Rel.junc (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun a => [a]) (Lang.listRelator.map R0)) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap R0 (Relation.Comp (β := B.nonEmpty.El) (@«L⁺».rel A B R0) (@Lang.toListDen B))) (Core.Rel.graph fun p => p.1 :: p.2)) : _root_.Rel (A.El ⊕ (A.prod A.nonEmpty).El) B.arr.El) ((@Lang.toListDen B)° : B.arr.El → B.nonEmpty.El → Prop) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [«L⁺»] (pairProdMap.rel (A := A.prod A.nonEmpty) (B := B) (C := B.nonEmpty) (D := B) (E := B.arr) (Core.Rel.graph Prod.fst ≫ R0) (Core.Rel.graph Prod.snd ≫ @«L⁺».rel A B R0) (Eq) (@Lang.toListDen B))
        _ = (Relation.Comp (β := B.arr.El) (Core.Rel.junc (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun a => [a]) (Lang.listRelator.map R0)) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap R0 (Relation.Comp (β := A.arr.El) (@Lang.toListDen A) (Lang.listRelator.map R0)) : _root_.Rel (A.El × A.nonEmpty.El) (B.El × B.arr.El)) (Core.Rel.graph fun p => p.1 :: p.2 : _root_.Rel (B.prod B.arr).El B.arr.El)) : _root_.Rel (A.El ⊕ (A.prod A.nonEmpty).El) B.arr.El) ((@Lang.toListDen B)° : B.arr.El → B.nonEmpty.El → Prop) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [«L⁺»] (lplusToList' (A := A) (B := B) R0)
        _ = (Relation.Comp (β := B.arr.El) (Core.Rel.junc (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun a => [a]) (Lang.listRelator.map R0)) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A) : _root_.Rel (A.El × A.nonEmpty.El) (A.El × A.arr.El)) (Relation.Comp (β := (B.prod B.arr).El) (Core.Rel.rprodMap R0 (Lang.listRelator.map R0)) (Core.Rel.graph fun p => p.1 :: p.2) : (A.prod A.arr).El → B.arr.El → Prop)) : _root_.Rel (A.El ⊕ (A.prod A.nonEmpty).El) B.arr.El) ((@Lang.toListDen B)° : B.arr.El → B.nonEmpty.El → Prop) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [] (pairProdMap.rel (A := A.prod A.nonEmpty) (B := A) (C := A.arr) (D := B) (E := B.arr) (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ≫ @Lang.toListDen A) R0 (Lang.listRelator.map R0))
        _ = (Relation.Comp (β := B.arr.El) (Core.Rel.junc (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun a => [a]) (Lang.listRelator.map R0)) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Relation.Comp (β := A.arr.El) (Core.Rel.graph fun p => p.1 :: p.2) (Lang.listRelator.map R0))) : _root_.Rel (A.El ⊕ (A.prod A.nonEmpty).El) B.arr.El) ((@Lang.toListDen B)° : B.arr.El → B.nonEmpty.El → Prop) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [] (consNat.rel (A := A) (B := B) R0)
        _ = (Relation.Comp (β := A.arr.El) (Core.Rel.junc (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Core.Rel.graph fun p => p.1 :: p.2)) : _root_.Rel (A.El ⊕ (A.prod A.nonEmpty).El) A.arr.El) (Relation.Comp (β := B.arr.El) (Lang.listRelator.map R0) (@Lang.toListDen B)° : A.arr.El → B.nonEmpty.El → Prop) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [] (juncComp.rel (A := A) (G := A.arr) (B := A.prod A.nonEmpty) (H := B.arr) (Core.Rel.graph fun a => [a]) (Relation.Comp (β := (A.prod A.arr).El) (Core.Rel.rprodMap Eq (@Lang.toListDen A)) (Core.Rel.graph fun p => p.1 :: p.2)) (Lang.listRelator.map R0))
        _ = (Relation.Comp (β := A.nonEmpty.El) (@al.rel A) (@«L⁺».rel A B R0) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [al, «L⁺»] (alBridge.rel («alBridge#0» := A))
        _ = (Relation.Comp (β := A.nonEmpty.El) (@al.rel A) (@«L⁺».rel A B R0) : _root_.Rel (A.El ⊕ A.El × { l : List A.El // l ≠ [] }) { l : List B.El // l ≠ [] }) := by rel_step [«L⁺»] rfl

end Rel.Programs
