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
    theorem prodCrossR(A : C ⟶ E, B : D ⟶ G) : (A×𝟙)(𝟙×B) = A×B := calc
      (A×𝟙)(𝟙×B)
        = := pairProdMap(π₁ A, π₂, 𝟙, B)
      A×B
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
    lean theorem concatNat' {A B : Obj} (S : _root_.Rel A.El B.El) :
        (Core.Rel.graph fun xss => xss.flatten) ≫ Rel.Lang.listRelator.map S =
          Rel.Lang.listRelator.map (Rel.Lang.listRelator.map S) ≫ Core.Rel.graph fun xss => xss.flatten := calc
      ((Core.Rel.graph fun xss => xss.flatten) ≫ Rel.Lang.listRelator.map S :
          _root_.Rel (List (List A.El)) (List B.El))
      _ = (Rel.Lang.foldDen (E := A.arr) (ran (X0 := Obj.one) (X1 := A.arr) Rel.Lang.nilDen)
            (Core.Rel.graph fun p => p.1 ++ p.2) ≫ Rel.Lang.listRelator.map S :
            _root_.Rel (List (List A.El)) (List B.El)) := by
        rel_step [] (@concatFold.rel A)
      _ = (Rel.Lang.foldDen (E := A.arr) (ran (X0 := Obj.one) (X1 := B.arr) Rel.Lang.nilDen)
            (Core.Rel.rprodMap (𝟙 _) (Rel.Lang.listRelator.map S) ≫ Core.Rel.graph fun p => p.1 ++ p.2) :
            _root_.Rel (List (List A.El)) (List B.El)) := by
        rel_step [] (foldFusion.rel (B := A.arr) (A := A.arr) (C := B.arr)
          (Rel.Lang.nilDen (A := Obj.one) (B := A)) (Core.Rel.graph fun p => p.1 ++ p.2)
          (Rel.Lang.nilDen (A := Obj.one) (B := B))
          (Core.Rel.rprodMap (𝟙 _) (Rel.Lang.listRelator.map S) ≫ Core.Rel.graph fun p => p.1 ++ p.2)
          (Rel.Lang.listRelator.map S)
          (nilF.rel («nilF#0» := Obj.one) S) (catStep.rel S))
      _ = (Rel.Lang.listRelator.map (Rel.Lang.listRelator.map S) ≫
            Rel.Lang.foldDen (E := B.arr) (ran (X0 := Obj.one) (X1 := B.arr) Rel.Lang.nilDen)
              (Core.Rel.graph fun p => p.1 ++ p.2) : _root_.Rel (List (List A.El)) (List B.El)) := by
        rel_step [] (fmapFusion.rel (A := A.arr) (B := B.arr) (C := B.arr))
      _ = (Rel.Lang.listRelator.map (Rel.Lang.listRelator.map S) ≫ Core.Rel.graph fun xss => xss.flatten :
            _root_.Rel (List (List A.El)) (List B.El)) := by
        rel_step [] (@concatFold.rel B)
    theorem catNat(S : A ⟶ B) : (L(S)×L(S)) cat = cat L(S) by Rel.Lang.Tm.catNat_den
    theorem concatFold : ⦇nil, cat⦈ = concat by Rel.Lang.Tm.concatFold_den
    theorem nilF(S : A ⟶ B) : nil L(S) = nil := calc
      nil L(S)
        = := typeFunctor(S)
      nil ⦇nil, (S×𝟙)cons⦈ʳ
        = := foldrNil(nil, (S×𝟙)cons)
      ⊤ nil
        = := topNil
      nil
    theorem foldFusion(e : 1 ⟶ B, f : B×A ⟶ B, e' : 1 ⟶ C, g : C×A ⟶ C, T : B ⟶ C) if e T = e', f T = (T×𝟙) g then ⦇e, f⦈ T = ⦇e', g⦈ by Rel.Lang.Tm.fold_fusion_den  -- Freyd.Alg.relCata_fusion, 02-categories.typ:96
    theorem fmapFusion(f : A ⟶ B, e : 1 ⟶ C, S : C×B ⟶ C) : L(f) ⦇e,S⦈ = ⦇e, (𝟙×f) S⦈ by Rel.Lang.Tm.fmap_fold_den

    up : [A] ⟶ [A] ≜ ⟨drop({(∗,1)}), at(0) τ elems⟩cat
    down : [A] ⟶ [A] ≜ ⟨take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)})⟩cat

    -- the laws of the primitives `up` and `down` are made of: each moves positions only, so `L(S)` passes it
    theorem forkLe(X : A ⟶ B, R : B ⟶ C, T : B ⟶ D) : X ⟨R, T⟩ ⊑ ⟨X R, X T⟩ by Rel.Lang.Tm.comp_pair_le_den
    theorem catFork(X : C ⟶ [A], Y : C ⟶ [A], S : A ⟶ B) : ⟨X L(S), Y L(S)⟩ cat = ⟨X, Y⟩ cat L(S) := calc
      ⟨X L(S), Y L(S)⟩ cat
        = := pairProdMap(X, Y, L(S), L(S))
      ⟨X, Y⟩ (L(S)×L(S)) cat
        = := catNat(S)
      ⟨X, Y⟩ cat L(S)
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

    theorem downLax(S : A ⟶ B) : L(S) down ⊑ down L(S) := calc
      L(S) down
        := ≜ down
      L(S) ⟨take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)})⟩cat
        ⊑ := forkLe(L(S), take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)}))
      ⟨L(S) take({(∗,-1)}) at(0) τ elems, L(S) drop({(∗,-1)})⟩cat
        ⊑ := takeLastLax(S) by simp only [Lang.Tm.den, Lang.Tm.argDen, Lang.Val.bind_apply, ← Relation.comp_assoc] at h ⊢; gcongr; exact h
      ⟨take({(∗,-1)}) L(S) at(0) τ elems, L(S) drop({(∗,-1)})⟩cat
        ⊑ := headLax(S)
      ⟨take({(∗,-1)}) at(0) S τ elems, L(S) drop({(∗,-1)})⟩cat
        = := tauNat(S)
      ⟨take({(∗,-1)}) at(0) τ elems L(S), L(S) drop({(∗,-1)})⟩cat
        ⊑ := dropLastLax(S)
      ⟨take({(∗,-1)}) at(0) τ elems L(S), drop({(∗,-1)}) L(S)⟩cat
        = := catFork(take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)}), S)
      ⟨take({(∗,-1)}) at(0) τ elems, drop({(∗,-1)})⟩cat L(S)
        := ≜ down
      down L(S)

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
    theorem catStep(S : A ⟶ B) : cat L(S) = (L(S)×𝟙)((𝟙×L(S))cat) := calc
      cat L(S)
        = := catNat(S)
      (L(S)×L(S)) cat
        = := prodCrossR(L(S), L(S))
      (L(S)×𝟙)((𝟙×L(S))cat)

    theorem concatNat(S : A ⟶ B) : concat L(S) = L(L(S)) concat := calc
      concat L(S)
        = := concatFold
      ⦇nil, cat⦈ L(S)
        = := foldFusion(nil, cat, nil, (𝟙×L(S))cat, L(S))
      ⦇nil, (𝟙×L(S))cat⦈
        = := fmapFusion(L(S), nil, cat)
      L(L(S)) ⦇nil, cat⦈
        = := concatFold
      L(L(S)) concat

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
    theorem toListNonEmpty : toList nonEmpty = toList := calc
      toList nonEmpty
        = := toNonEmptyToList
      toList toNonEmpty toList
        = := toListToNonEmpty
      𝟙 toList
        := ≜ L⁺
      toList
    theorem lplusToList(R : A ⟶ B) : L⁺(R) toList = toList L(R) := calc
      L⁺(R) toList
        := ≜ L⁺
      toList L(R) toNonEmpty toList
        = := toNonEmptyToList
      toList L(R) nonEmpty
        = := fmapNonEmpty(R)
      toList nonEmpty L(R)
        = := toListNonEmpty
      toList L(R)

    -- the relator laws of `L⁺` (AOP §5.1), from `L`'s through `toList` and `toNonEmpty`
    theorem lplusId : L⁺(𝟙) = 𝟙 := calc
      L⁺(𝟙)
        := ≜ L⁺
      toList L(𝟙) toNonEmpty
        = := Lid
      toList 𝟙 toNonEmpty
        := ≜ L⁺
      toList toNonEmpty
        = := toListToNonEmpty
      𝟙
    theorem lplusComp(R : A ⟶ B, S : B ⟶ C) : L⁺(R S) = L⁺(R) L⁺(S) := calc
      L⁺(R S)
        := ≜ L⁺
      toList L(R S) toNonEmpty
        = := Fcomp(R, S)
      toList L(R) L(S) toNonEmpty
        = := lplusToList(R)
      L⁺(R) toList L(S) toNonEmpty
        := ≜ L⁺
      L⁺(R) L⁺(S)
    theorem lplusMono(R : A ⟶ B, S : A ⟶ B) if R ⊑ S then L⁺(R) ⊑ L⁺(S) := calc
      L⁺(R)
        := ≜ L⁺
      toList L(R) toNonEmpty
        ⊑ := Lmono(R, S)
      toList L(S) toNonEmpty
        := ≜ L⁺
      L⁺(S)
    theorem lplusConv(R : A ⟶ B) : L⁺(R°) = L⁺(R)° := calc
      L⁺(R°)
        := ≜ L⁺
      toList L(R°) toNonEmpty
        = := Lconv(R)
      toList L(R)° toNonEmpty
        := ≜ L⁺
      L⁺(R)°

    -- Lambek: `al` is an isomorphism, `al°` its inverse
    theorem alConvAl : al° al = 𝟙 by Rel.Lang.alConvAl_den
    theorem alAlConv : al al° = 𝟙 by Rel.Lang.alAlConv_den
    -- `al` read on the arrays: the singleton, or the head in front of the tail
    theorem alBridge : al toList = [τ elems, (𝟙×toList) cons] by Rel.Lang.alBridge_den

    -- `pairProdMap` is aopA5_2's; aopA5_3's `juncComp` is restated, its program being red
    theorem juncComp(R : A ⟶ G, S : B ⟶ G, T : G ⟶ H) : [R, S] T = [R T, S T] by Rel.Lang.Tm.junc_comp_den
    theorem inlJunc(Z : A ⟶ G, U : B ⟶ G) : inl [Z, U] = Z by Rel.Lang.Tm.gFnInl_den
    theorem inrJunc(Z : A ⟶ G, U : B ⟶ G) : inr [Z, U] = U by Rel.Lang.Tm.gInr_den
    theorem prodComp(R : C ⟶ D, S : D ⟶ E) : (𝟙×R)(𝟙×S) = (𝟙×(R S)) := calc
      (𝟙×R)(𝟙×S)
        = := pairProdMap(π₁, π₂ R, 𝟙, S)
      (𝟙×(R S))

    -- cancellation: `al ⦇h⦈ = F(𝟙, ⦇h⦈) h`, `fold1`'s two equations read through the bridge
    theorem foldCancel(h : A + (A×B) ⟶ B) : al cata(h) = F(𝟙, cata(h)) h := calc
      al cata(h)
        := ≜ cata
      al toList fold1(inl h, inr h)
        = := alBridge
      [τ elems, (𝟙×toList) cons] fold1(inl h, inr h)
        = := juncComp(τ elems, (𝟙×toList) cons, fold1(inl h, inr h))
      [τ elems fold1(inl h, inr h), (𝟙×toList) cons fold1(inl h, inr h)]
        = := fold1Tau(inl h, inr h)
      [inl h, (𝟙×toList) cons fold1(inl h, inr h)]
        = := toListNonEmpty
      [inl h, (𝟙×(toList nonEmpty)) cons fold1(inl h, inr h)]
        = := prodComp(toList, nonEmpty)
      [inl h, (𝟙×toList) (𝟙×nonEmpty) cons fold1(inl h, inr h)]
        = := fold1Cons(inl h, inr h)
      [inl h, (𝟙×toList) (𝟙×fold1(inl h, inr h)) inr h]
        = := prodComp(toList, fold1(inl h, inr h))
      [inl h, (𝟙×(toList fold1(inl h, inr h))) inr h]
        := ≜ cata
      [𝟙 inl h, (𝟙×cata(h)) inr h]
        = := juncComp(𝟙 inl, (𝟙×cata(h)) inr, h)
      [𝟙 inl, (𝟙×cata(h)) inr] h
        := ≜ cata
      F(𝟙, cata(h)) h

    -- the universal property: `al X = F(𝟙, X) h` is `fold1UP`'s equation of `toNonEmpty X`, split by `alSplit`
    theorem alSolve(X : L⁺ A ⟶ B, Y : A + (A×L⁺ A) ⟶ B) if h : al X = Y then X = al° Y := calc
      X
        := ≜ al
      𝟙 X
        = := alConvAl
      al° al X
        = := h
      al° Y
    theorem juncRecipJunc(U : A ⟶ D, V : B ⟶ D, R : A ⟶ C, S : B ⟶ C) : [U, V]° [R, S] = (U° R) ∪ (V° S) by Rel.Lang.Tm.junc_recip_junc_den
    -- `al°` read on the arrays: `alBridge` cited under `°`
    theorem alSplit(Y : A + (A×L⁺ A) ⟶ B) : toNonEmpty al° Y = (τ elems)° (inl Y) ∪ (cons° ((𝟙×toNonEmpty) (inr Y))) := calc
      toNonEmpty al° Y
        = := alBridge
      [τ elems, (𝟙×toList) cons]° Y
        = := juncComp(inl, inr, Y)
      [τ elems, (𝟙×toList) cons]° [inl Y, inr Y]
        = := juncRecipJunc(τ elems, (𝟙×toList) cons, inl Y, inr Y)
      (τ elems)° (inl Y) ∪ (cons° ((𝟙×toNonEmpty) (inr Y)))
    theorem upPremise(h : A + (A×B) ⟶ B, X : L⁺ A ⟶ B) if al X = F(𝟙, X) h then toNonEmpty X = (τ elems)° (inl h) ∪ (cons° ((𝟙×(toNonEmpty X)) (inr h))) := calc
      toNonEmpty X
        = := alSolve(X, F(𝟙, X) h)
      toNonEmpty al° F(𝟙, X) h
        = := alSplit(F(𝟙, X) h)
      (τ elems)° (inl F(𝟙, X) h) ∪ (cons° ((𝟙×toNonEmpty) (inr F(𝟙, X) h)))
        = := inlJunc(𝟙 inl, (𝟙×X) inr)
      (τ elems)° (𝟙 inl h) ∪ (cons° ((𝟙×toNonEmpty) (inr F(𝟙, X) h)))
        = := inrJunc(𝟙 inl, (𝟙×X) inr)
      (τ elems)° (𝟙 inl h) ∪ (cons° ((𝟙×toNonEmpty) (𝟙×X) inr h))
        = := prodComp(toNonEmpty, X)
      (τ elems)° (𝟙 inl h) ∪ (cons° ((𝟙×(toNonEmpty X)) inr h))
        := ≜ cata
      (τ elems)° (inl h) ∪ (cons° ((𝟙×(toNonEmpty X)) (inr h)))
    theorem foldUP(h : A + (A×B) ⟶ B, X : L⁺ A ⟶ B) if al X = F(𝟙, X) h then X = cata(h) := calc
      X
        := ≜ cata
      𝟙 X
        = := toListToNonEmpty
      toList toNonEmpty X
        = := fold1UP(inl h, inr h, toNonEmpty X)
      toList fold1(inl h, inr h)
        := ≜ cata
      cata(h)

    -- reflection: `⦇al⦈ = 𝟙`, the universal property at `X = 𝟙`
    theorem alId : al 𝟙 = F(𝟙, 𝟙) al := calc
      al 𝟙
        := ≜ al
      F(𝟙, 𝟙) al
    theorem foldReflect : cata(al) = 𝟙 := calc
      cata(al)
        = := foldUP(al, 𝟙)
      𝟙

    -- lax fusion (B&dM p.183): `F(𝟙,T) h ⊑ k T ⟹ ⦇h⦈ ⊑ ⦇k⦈ T`, `nonEmptyLaxFold_den` behind `toList`
    theorem nonEmptyLaxF(h : A + (A×B) ⟶ B, k : A + (A×D) ⟶ D, T : D ⟶ B) if F(𝟙, T) h ⊑ k T then fold1(inl h, inr h) ⊑ fold1(inl k, inr k) T by Rel.Lang.Tm.nonEmptyLaxFold_den
    theorem foldLax(h : A + (A×B) ⟶ B, k : A + (A×D) ⟶ D, T : D ⟶ B) if F(𝟙, T) h ⊑ k T then cata(h) ⊑ cata(k) T := calc
      cata(h)
        := ≜ cata
      toList fold1(inl h, inr h)
        ⊑ := nonEmptyLaxF(h, k, T)
      toList fold1(inl k, inr k) T
        := ≜ cata
      cata(k) T

    -- naturality of `al`: the singleton and `cons` are natural, and `L⁺(R)` is `L(R)` on the arrays
    theorem alNat(R : A ⟶ B) : F(R, L⁺(R)) al = al L⁺(R) := calc
      F(R, L⁺(R)) al
        := ≜ al
      F(R, L⁺(R)) al 𝟙
        = := toListToNonEmpty
      F(R, L⁺(R)) al toList toNonEmpty
        = := alBridge
      F(R, L⁺(R)) [τ elems, (𝟙×toList) cons] toNonEmpty
        := ≜ al
      [R inl, (R×L⁺(R)) inr] [τ elems, (𝟙×toList) cons] toNonEmpty
        = := juncComp(R inl, (R×L⁺(R)) inr, [τ elems, (𝟙×toList) cons])
      [R inl [τ elems, (𝟙×toList) cons], (R×L⁺(R)) inr [τ elems, (𝟙×toList) cons]] toNonEmpty
        = := inlJunc(τ elems, (𝟙×toList) cons)
      [R τ elems, (R×L⁺(R)) inr [τ elems, (𝟙×toList) cons]] toNonEmpty
        = := inrJunc(τ elems, (𝟙×toList) cons)
      [R τ elems, (R×L⁺(R)) (𝟙×toList) cons] toNonEmpty
        = := tauNat(R)
      [τ elems L(R), (R×L⁺(R)) (𝟙×toList) cons] toNonEmpty
        = := pairProdMap(π₁ R, π₂ L⁺(R), 𝟙, toList)
      [τ elems L(R), ⟨π₁ R, π₂ L⁺(R) toList⟩ cons] toNonEmpty
        = := lplusToList(R)
      [τ elems L(R), ⟨π₁ R, π₂ toList L(R)⟩ cons] toNonEmpty
        = := pairProdMap(π₁ 𝟙, π₂ toList, R, L(R))
      [τ elems L(R), (𝟙×toList) (R×L(R)) cons] toNonEmpty
        = := consNat(R)
      [τ elems L(R), (𝟙×toList) cons L(R)] toNonEmpty
        = := juncComp(τ elems, (𝟙×toList) cons, L(R))
      [τ elems, (𝟙×toList) cons] L(R) toNonEmpty
        = := alBridge
      al toList L(R) toNonEmpty
        := ≜ L⁺
      al L⁺(R)

end Rel.Programs
