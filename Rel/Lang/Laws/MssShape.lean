module 
public import Rel.Lang.MssScan
public import Rel.Lang.Laws.MssEst
 @[expose] public section

/-! # `mss = shape` on the program `mss`

`(𝟙÷∋)E(suffix prefix sum)est(≥) = (𝟙÷∋)E(suffix)E((𝟙÷∋)E(prefix sum)est(≥))est(≥)`: `absorption` and `Eunion` turn the
left side into `sets E(∋) est(≥)`, `estUnion` (`Tm.estUnion_den`) into `sets E(est(≥)) est(≥)`, and `Ecomp` folds that into
the right side. The three laws need `Λ(suffix)`, `Λ(prefix sum)` and `Λ(suffix Λ(prefix sum))` to have an array at every
point, which holds with no guard: the target of `sum` is the finite `i64`, the suffixes of a list are finitely many. -/

namespace Rel.Lang
open Rel.Kernel
open Rel.Core.Rel hiding inl inr junc

/-- `toShape` on relations: `S` is `suffix`, `P` is `prefix sum`, `E` an extreme; `hE` is `estUnion` unfolded. -/
theorem toShape_rel {X Y B : Obj} (S : _root_.Rel (Obj.El X) (Obj.El (.arr Y))) (P : _root_.Rel (Obj.El (.arr Y)) (Obj.El B))
    (E : _root_.Rel (Obj.El (.arr B)) (Obj.El B))
    (hS : ∀ a, ∃ ys, lamDen S a ys) (hP : ∀ a, ∃ ys, lamDen P a ys)
    (hT : ∀ a, ∃ ys, lamDen (S ≫ lamDen P) a ys)
    (hE : ((lamDen S ≫ lamDen (memDen ≫ lamDen P)) ≫ lamDen (memDen ≫ memDen)) ≫ E =
      ((lamDen S ≫ lamDen (memDen ≫ lamDen P)) ≫ lamDen (memDen ≫ E)) ≫ E) :
    lamDen (S ≫ P) ≫ E = lamDen S ≫ lamDen (memDen ≫ (lamDen P ≫ E)) ≫ E := by
  have e1 := lamDen_comp_lam_mem S (lamDen P) hS
  have e2 : lamDen (S ≫ P) = (lamDen S ≫ lamDen (memDen ≫ lamDen P)) ≫ lamDen (memDen ≫ memDen) := by
    rw [← lamDen_comp_lam_mem S P hS, Relation.comp_assoc]
    exact congrArg (lamDen S ≫ ·) (EDen_union P hP)
  have e3 := lamDen_comp_lam_mem (S ≫ lamDen P) E hT
  have e4 := lamDen_comp_lam_mem S (lamDen P ≫ E) hS
  rw [e2, hE, e1, e3, ← Relation.comp_assoc, e4]
  simp only [Relation.comp_assoc]

/-- `Λ(suffix Λ(P))` has an array at every list of a flat object `B`, `P` having a value array at every list. -/
theorem lamSuffixLam_total {B C : Obj} (hC : C.flat = true)
    (P : _root_.Rel (Obj.El (.arr B)) (Obj.El C)) (hP : ∀ a, ∃ ys, lamDen P a ys) (xs : List B.El) :
    ∃ ys, lamDen (A := .arr B) (B := .arr C) (splitDen false B.El ≫ lamDen P) xs ys := by
  classical
  refine lamDen_total (A := .arr B) (B := .arr C) _ xs
    (((List.range (xs.length + 1)).map xs.drop).map fun s => Classical.choose (hP s)) (fun b ⟨s, hs, hb⟩ => ?_)
    fun b c _ _ e => arr_key_inj C b c (fun x _ y _ e' => Obj.key_inj C x y e') e
  have h : s <:+ xs := by simpa [splitDen_iff] using hs
  have h := List.suffix_iff_eq_drop.1 h
  refine List.mem_map.2 ⟨s, List.mem_map.2 ⟨_, List.mem_range.2 (by omega), h.symm⟩, ?_⟩
  exact lamDen_unique P (Classical.choose_spec (hP s)) hb

/-- **`toShape` on the program `mss`**: `mss = shape`, with the same literals as `Tm.estUnion_den` (`T` the one-row table
    of `zero`, `U` the universe of the sums). No guard: no premise past those of `estUnion`. -/
theorem Tm.toShape_den {n : USize} {ws ws0 : List Nat} {hw : QAtomicType.i64.width.isSome = true}
    {hw0 : QAtomicType.i64.width.isSome = true}
    (hb : ∀ U : Vals (.atom .i64) n, U = (Gen.atom .i64 n ws hw).1 → ∀ i, Bnd (U.row i) := by
      intro U hU i; rw [hU]; exact Rel.Lang.Gen.atom_bnd (i := i))
    (hz0 : ∀ i : Fin (USize.ofNat 1).toNat, ∃ j : Fin n.toNat,
      (Gen.atom .i64 n ws hw).1.get j = (Gen.atom .i64 (USize.ofNat 1) ws0 hw0).1.get i := by
      atom_mem)
    (ρ : Val) [Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.«≥», [.atom .i64], [0], .atom .i64, .atom .i64,
      ((Tm.leq (.var 0)).conv : Tm (.atom .i64) (.atom .i64))⟩]
    [Callee.Holds ρ.δ ⟨`Rel.Prelude.prelude.sum, [], [0], _, _,
      Tm.fold (Tm.ran (Tm.val (Gen.relV Obj.one (.atom .i64) (USize.ofNat 1) (Gen.oneV false (USize.ofNat 1))
        (Gen.atom .i64 (USize.ofNat 1) ws0 hw0)).1)) (Tm.cut2 (arithRow "plus") (Tm.var 0))⟩] :
    let T := (Gen.relV Obj.one (.atom .i64) (USize.ofNat 1) (Gen.oneV false (USize.ofNat 1))
      (Gen.atom .i64 (USize.ofNat 1) ws0 hw0)).1
    let U := (Gen.atom .i64 n ws hw).1
    Tm.den ρ (Tm.comp (Tm.lam (Tm.comp (Tm.comp (Tm.prim (rowOf "suffix") : Tm (.arr (.atom .i64)) (.arr (.atom .i64)))
        (Tm.prim (rowOf "prefix"))) (Tm.sumTm T (Tm.uni U))))
      (Tm.est (Tm.dom (Tm.outr.meet (Tm.outl.comp (Tm.geqTm U)))))) =
    Tm.den ρ (Tm.outerTm (Tm.comp (Tm.prim (rowOf "prefix") : Tm (.arr (.atom .i64)) (.arr (.atom .i64)))
      (Tm.sumTm T (Tm.uni U))) (Tm.est (Tm.dom (Tm.outr.meet (Tm.outl.comp (Tm.geqTm U)))))) := by
  have hE := Tm.estUnionList_den (hb := hb) (hz0 := hz0) ρ
  dsimp only at hE ⊢
  rw [Tm.outerSetJ_den]
  generalize (Gen.relV Obj.one (.atom .i64) (USize.ofNat 1) (Gen.oneV false (USize.ofNat 1))
    (Gen.atom .i64 (USize.ofNat 1) ws0 hw0)).1 = T at hE ⊢
  generalize (Gen.atom .i64 n ws hw).1 = U at hE ⊢
  generalize Tm.est (Tm.dom (Tm.outr.meet (Tm.outl.comp (Tm.geqTm U)))) = EST at hE ⊢
  simp only [Tm.den, Prim.den_suffix, Prim.den_prefix] at hE ⊢
  let Sf : _root_.Rel (Obj.El (.arr (.atom .i64))) (Obj.El (.arr (.atom .i64))) := splitDen false (Obj.atom .i64).El
  let Sp : _root_.Rel (Obj.El (.arr (.atom .i64))) (Obj.El (.arr (.atom .i64))) := splitDen true (Obj.atom .i64).El
  have hP : ∀ a, ∃ ys, lamDen (Sp ≫ Tm.den ρ (Tm.sumTm T (Tm.uni U))) a ys :=
    fun a => lamDen_of_flat (B := .atom .i64) rfl _ a
  have key := toShape_rel Sf (Sp ≫ Tm.den ρ (Tm.sumTm T (Tm.uni U))) (Tm.den ρ EST)
    (lamSuffix_total (B := .atom .i64) rfl) hP
    (lamSuffixLam_total (B := .atom .i64) (C := .atom .i64) rfl _ hP) hE
  simp only [Relation.comp_assoc] at key ⊢
  exact key

/-- `(𝟙÷∋)E(suffix)E(J)est(Q)` reads `J` only at the suffixes of its argument (`Tm.outer_congr` is `J = Λ(IN) est`). -/
theorem Tm.outerJ_congr (ρ : Val) {B : Obj} (EST J1 J2 : Tm B.arr B) (xs : B.arr.El)
    (h : ∀ s, s <:+ xs → ∀ w, J1.den ρ s w ↔ J2.den ρ s w) (w : B.El) :
    (Tm.comp (Tm.comp (Tm.lam (Tm.prim (rowOf "suffix") : Tm B.arr B.arr)) (Tm.lam (Tm.comp Tm.mem J1))) EST).den ρ xs w ↔
    (Tm.comp (Tm.comp (Tm.lam (Tm.prim (rowOf "suffix") : Tm B.arr B.arr)) (Tm.lam (Tm.comp Tm.mem J2))) EST).den ρ xs w := by
  simp only [Tm.den]
  refine exists_congr fun L => and_congr_left' (exists_congr fun ys => and_congr_right fun hys => ?_)
  have hs : ∀ s, s ∈ ys → s <:+ xs := fun s hs => by
    have := ((lamDen_iff _ _ _).1 hys).2 s |>.1 hs
    simpa [Prim.den_suffix, splitDen_iff] using this
  have hm : ∀ (ys : B.arr.arr.El) (s : B.arr.El), memDen ys s ↔ s ∈ ys := fun _ _ => Iff.rfl
  simp only [lamDen_iff, hm]
  exact and_congr_right fun _ => forall_congr' fun b => iff_congr Iff.rfl
    (exists_congr fun s => and_congr_right fun hsm => h s (hs s hsm) b)

/-- A fold stays inside an invariant `I` of its values, the elements in `J`. -/
theorem foldrDen_inv {E V : Obj} (Z : _root_.Rel (Obj.El V) (Obj.El V)) (S : _root_.Rel (Obj.El (.prod E V)) (Obj.El V))
    (I : V.El → Prop) (J : E.El → Prop) (hZ : ∀ u, (∃ a, Z a u) → I u)
    (hS : ∀ x u w, J x → I u → S (x, u) w → I w) :
    ∀ xs : List E.El, (∀ x ∈ xs, J x) → ∀ w, foldrDen Z S xs w → I w
  | [], _, w, h => hZ w ((foldrDen_empty ..).1 h)
  | x :: xs, hx, w, h => by
    obtain ⟨u, hu, hs⟩ := (foldrDen_cons ..).1 h
    exact hS x u w (hx x List.mem_cons_self)
      (foldrDen_inv Z S I J hZ hS xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) u hu) hs

/-- Two folds agree where their seeds agree and their steps agree on arguments inside the invariant `I`, `J`. -/
theorem foldrDen_congr_inv {E V : Obj} (Z Z' : _root_.Rel (Obj.El V) (Obj.El V))
    (S S' : _root_.Rel (Obj.El (.prod E V)) (Obj.El V)) (I : V.El → Prop) (J : E.El → Prop)
    (hZ : ∀ u, (∃ a, Z a u) ↔ (∃ a, Z' a u)) (hZI : ∀ u, (∃ a, Z a u) → I u)
    (hSI : ∀ x u w, J x → I u → S (x, u) w → I w) (hS : ∀ x u w, J x → I u → (S (x, u) w ↔ S' (x, u) w)) :
    ∀ xs : List E.El, (∀ x ∈ xs, J x) → ∀ w, foldrDen Z S xs w ↔ foldrDen Z' S' xs w
  | [], _, w => by rw [foldrDen_empty, foldrDen_empty]; exact hZ w
  | x :: xs, hx, w => by
    rw [foldrDen_cons, foldrDen_cons]
    have hx' := hx x List.mem_cons_self
    have ih := foldrDen_congr_inv Z Z' S S' I J hZ hZI hSI hS xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    refine exists_congr fun u => ?_
    constructor
    · rintro ⟨hu, hs⟩
      exact ⟨(ih u).1 hu, (hS x u w hx' (foldrDen_inv Z S I J hZI hSI xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) u hu)).1 hs⟩
    · rintro ⟨hu, hs⟩
      exact ⟨(ih u).2 hu, (hS x u w hx' (foldrDen_inv Z S I J hZI hSI xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) u ((ih u).2 hu))).2 hs⟩

/-- `E(suffix)E(J)` reads `J` only through its denotation, so equal denotations of `J` give equal images (a calc step
    under `E(suffix)E(…)`, which no context rewrite places). -/
theorem Tm.outerSetJ_congr (ρ : Val) {B : Obj} (S : Tm B.arr B.arr) {J1 J2 : Tm B.arr B} (EST : Tm B.arr B)
    (h : J1.den ρ = J2.den ρ) :
    (Tm.comp S (Tm.outerSetJ J1 EST)).den ρ = (Tm.comp S (Tm.outerSetJ J2 EST)).den ρ := by
  simp only [Tm.den, h]

/-- The seed `A` of a fold inside `E(suffix)E(G ⦇ran(A), St⦈ʳ)` is read through its denotation only. -/
theorem Tm.outerFoldSeed_congr (ρ : Val) {B : Obj} (S G : Tm B.arr B.arr) {A A' : Tm .one B} (St : Tm (B.prod B) B)
    (EST : Tm B.arr B) (h : A.den ρ = A'.den ρ) :
    (Tm.comp S (Tm.outerSetJ (Tm.comp G (Tm.foldr (Tm.ran A) St)) EST)).den ρ =
    (Tm.comp S (Tm.outerSetJ (Tm.comp G (Tm.foldr (Tm.ran A') St)) EST)).den ρ := by
  refine Tm.outerSetJ_congr ρ S EST ?_
  simp only [Tm.den, Tm.ran_den, h]

/-- A suffix of a safe input is safe, so a guard on the argument of the inner image is redundant. -/
theorem Tm.safeSuffixImage_den {B : Obj} {Sum J EST : Tm B.arr B} (ρ : Val) :
    (Tm.comp (Tm.safeTm Sum) (Tm.outerSetJ J EST)).den ρ =
    (Tm.comp (Tm.safeTm Sum) (Tm.outerSetJ (Tm.comp (Tm.safeTm Sum) J) EST)).den ρ := by
  funext xs w
  apply propext
  rw [Tm.safeComp_den, Tm.safeComp_den, Tm.outerSetJ_den, Tm.outerSetJ_den]
  refine and_congr_right fun hg => Tm.outerJ_congr ρ EST _ _ xs (fun s hs v => ?_) w
  exact (and_iff_right (hg.infix hs.isInfix)).symm.trans (Tm.safeComp_den ρ Sum J s v).symm

end Rel.Lang
