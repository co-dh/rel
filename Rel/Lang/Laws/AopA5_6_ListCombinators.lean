import Rel.Lang.Laws.AopS2_10
import Rel.Lang.Laws.LamTotal
import Rel.Lang.Laws.AopA4_6
import Rel.Lang.Laws.AopA5_3
import Rel.Lang.Laws.AopA7_7_Filter
import Rel.Programs.Prelude
import Rel.Lang.PreludeLoop

/-! # List-combinator laws of freyd `AOP/A5_6_ListCombinators.lean`, on the concrete core

`Rel/Programs/Aop/A5_6_ListCombinators.lean` states each as `theorem <name> … by Rel.Lang.Tm.<name>_den`. -/

namespace Rel.Lang
open Tab Rel.Rep
open scoped Rel.Core.Rel
open Rel.Core.Rel hiding inl inr junc

/-- `Λ(R S) = Λ(R) E(S)`, `E(S) = Λ(∋ S)`: the image of the set `Λ(R)` under `S`, when `Λ(R)` has a set at every point
    (`dom(Λ(R)) = 𝟙`). `EDen_comp` is the case `R = ∋ R'`. -/
theorem Tm.lamE_den {A B C : Obj} {R : Tm A B} {S : Tm B C} (ρ : Val)
    (h : (Tm.dom R.setLam).den ρ = (Tm.id (A := A)).den ρ) :
    (Tm.comp R S).setLam.den ρ = (Tm.comp R.setLam S.setImage).den ρ :=
  (Tm.setAbsorption_den ρ h).symm

/-- `Λ(nil) = nil Λ(𝟙)`: `nil` is a map at every source, so `Tm.singleton_natural_den` needs no premise. -/
theorem Tm.lamNilSingleton_den {A B : Obj} (ρ : Val) :
    (Tm.comp (Tm.nil (A := A) (B := B)) (Tm.id (A := .arr B)).setLam).den ρ = (Tm.nil (A := A) (B := B)).setLam.den ρ :=
  Tm.singleton_natural_den ρ
    (Core.Rel.ext fun a b => by
      rw [Tm.dom_den]
      simp only [Tm.den, Tm.nil, Prim.den_nilRow, nilDen]
      exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, [], rfl, rfl⟩⟩)
    (fun a b h => by
      simp only [Tm.den, Tm.nil, Prim.den_nilRow, nilDen, Core.Rel.graph, flip, Function.flip_def] at h ⊢
      obtain ⟨_, rfl, rfl⟩ := h; rfl)


/-- `⟨π₁,S⟩ π₂ = S`: the first component is total. -/
theorem Tm.pairOutr_den {B C D : Obj} {S : Tm (.prod B C) D} (ρ : Val) :
    (Tm.comp (Tm.pair Tm.outl S) Tm.outr).den ρ = S.den ρ := by
  simp only [Tm.den]
  exact Core.Rel.ext fun a d => ⟨fun ⟨y, ⟨_, hy⟩, hd⟩ => by subst hd; exact hy, fun h => ⟨(a.1, d), ⟨rfl, h⟩, rfl⟩⟩

/-- `Λ(π₂ R) = π₂ Λ(R)`: the second projection is a map, so `Tm.lam_fusion_den` needs no premise. -/
theorem Tm.lamOutr_den {B C D : Obj} {R : Tm C D} (ρ : Val) :
    (Tm.comp (Tm.outr (A := B) (B := C)) R).setLam.den ρ = (Tm.comp Tm.outr R.setLam).den ρ :=
  Tm.lam_fusion_den ρ
    (Core.Rel.ext fun a b => by
      simp only [Tm.dom_den, Tm.den]
      exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, a.2, rfl, rfl⟩⟩)
    (fun a b h => by
      simp only [Tm.den, flip, Function.flip_def, Core.Rel.graph] at h ⊢
      obtain ⟨_, rfl, rfl⟩ := h; rfl)

/-- `[R inl, S inr] [P, Q] = [R P, S Q]`: a sum map before a junction is the junction of the branches. -/
theorem Tm.sumMapJunc_den {A A' B B' C : Obj} {R : Tm A B} {S : Tm A' B'} {P : Tm B C} {Q : Tm B' C} (ρ : Val) :
    (Tm.comp (Tm.junc (Tm.comp R Tm.inl) (Tm.comp S Tm.inr)) (Tm.junc P Q)).den ρ
      = (Tm.junc (Tm.comp R P) (Tm.comp S Q)).den ρ := by
  rw [Tm.junc_comp_den]
  have h1 := Tm.u1_junc_den (R := P) (S := Q) ρ
  have h2 := Tm.u2_junc_den (R := P) (S := Q) ρ
  simp only [Tm.den, Relation.comp_assoc] at h1 h2 ⊢
  rw [h1, h2]

/-- `Λ([𝟙 inl, X inr] [nil, S]) = [nil Λ(𝟙), Λ(X S)]`: `sumMapJunc`, `Λ` of a junction (`Tm.Λ_junc_den`) and
    `Λ(nil) = nil Λ(𝟙)` (`Tm.lamNilSingleton_den`). -/
theorem Tm.subseqAlgLam_den {N C D E : Obj} {X : Tm C D} {S : Tm D (.arr E)} (ρ : Val) :
    (Tm.comp (Tm.junc (Tm.comp Tm.id Tm.inl) (Tm.comp X Tm.inr))
        (Tm.junc (Tm.nil (A := N) (B := E)) S)).setLam.den ρ
      = (Tm.junc (Tm.comp (Tm.nil (A := N) (B := E)) (Tm.id (A := .arr E)).setLam) (Tm.comp X S).setLam).den ρ := by
  have e := Tm.sumMapJunc_den (R := (Tm.id (A := N))) (S := X) (P := (Tm.nil (A := N) (B := E))) (Q := S) ρ
  have l := Tm.Λ_junc_den (R := Tm.comp (Tm.id (A := N)) (Tm.nil (A := N) (B := E))) (S := Tm.comp X S) ρ
  have hn : (Tm.comp (Tm.id (A := N)) (Tm.nil (A := N) (B := E))).setLam.den ρ
      = (Tm.comp (Tm.nil (A := N) (B := E)) (Tm.id (A := .arr E)).setLam).den ρ := by
    rw [Tm.lamNilSingleton_den]; simp only [Tm.setLam, Tm.toSet, Tm.den, Relation.eq_comp]
  have e' : (Tm.comp (Tm.junc (Tm.comp Tm.id Tm.inl) (Tm.comp X Tm.inr)) (Tm.junc (Tm.nil (A := N) (B := E)) S)).setLam.den ρ
      = (Tm.junc (Tm.comp (Tm.id (A := N)) (Tm.nil (A := N) (B := E))) (Tm.comp X S)).setLam.den ρ := by
    simp only [Tm.setLam, Tm.toSet, Tm.den] at e ⊢; rw [e]
  rw [e', l]
  change Core.Rel.junc _ _ = Core.Rel.junc _ _
  rw [hn]

/-- `[Λ(nil), U] = [nil Λ(𝟙), U]`: `Tm.lamNilSingleton_den` in the first arm of a junction. -/
theorem Tm.lamNilJunc_den {N D E : Obj} {U : Tm D (.set (.arr E))} (ρ : Val) :
    (Tm.junc (Tm.nil (A := N) (B := E)).setLam U).den ρ
      = (Tm.junc (Tm.comp (Tm.nil (A := N) (B := E)) (Tm.id (A := .arr E)).setLam) U).den ρ := by
  have h := Tm.lamNilSingleton_den (A := N) (B := E) ρ
  change Core.Rel.junc (Tm.den ρ Tm.nil.setLam) _ = Core.Rel.junc (Tm.den ρ (Tm.comp Tm.nil (Tm.id (A := .arr E)).setLam)) _
  rw [h]

/-- The right fold with step `x :: u ∨ u` from `[]` relates `xs` to its sublists: keep or drop each head. -/
theorem foldrDen_sublist {E : Obj} {Te : _root_.Rel (Obj.El (.arr E)) (Obj.El (.arr E))}
    {TS : _root_.Rel (Obj.El (.prod E (.arr E))) (Obj.El (.arr E))} (hTe : ∀ v, (∃ a, Te a v) ↔ v = [])
    (hS : ∀ x u v, TS (x, u) v ↔ v = x :: u ∨ v = u) (xs w : List E.El) : foldrDen Te TS xs w ↔ w.Sublist xs := by
  induction xs generalizing w with
  | nil => rw [foldrDen_empty, hTe]; exact List.sublist_nil.symm
  | cons x xs ih =>
    rw [foldrDen_cons]
    constructor
    · rintro ⟨u, hu, h⟩
      rcases (hS x u w).1 h with rfl | rfl
      · exact ((ih u).1 hu).cons₂ x
      · exact ((ih w).1 hu).cons x
    · intro hw
      rcases List.sublist_cons_iff.1 hw with h1 | ⟨r, hr, h2⟩
      · exact ⟨w, (ih w).2 h1, (hS x w w).2 (Or.inr rfl)⟩
      · subst hr
        exact ⟨r, (ih r).2 h2, (hS x r _).2 (Or.inl rfl)⟩

/-- The left fold with step `u ++ [x] ∨ u` from `[]` relates `xs` to its sublists. -/
theorem foldDen_sublist {E : Obj} {Te : _root_.Rel (Obj.El (.arr E)) (Obj.El (.arr E))}
    {TS : _root_.Rel (Obj.El (.prod (.arr E) E)) (Obj.El (.arr E))} (hTe : ∀ v, (∃ a, Te a v) ↔ v = [])
    (hS : ∀ u x v, TS (u, x) v ↔ v = u ++ [x] ∨ v = u) (xs w : List E.El) : foldDen Te TS xs w ↔ w.Sublist xs := by
  obtain ⟨n, hn⟩ : ∃ n, xs.length = n := ⟨_, rfl⟩
  induction n generalizing xs w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    rw [foldDen_empty, hTe]; exact List.sublist_nil.symm
  | succ n ih =>
    obtain ⟨L, x, rfl⟩ := (List.eq_nil_or_concat xs).resolve_left (by rintro rfl; simp at hn)
    rw [List.concat_eq_append] at *
    have hL : L.length = n := by simpa using hn
    rw [foldDen_snoc, List.sublist_append_iff]
    constructor
    · rintro ⟨u, hu, h⟩
      rcases (hS u x w).1 h with rfl | rfl
      · exact ⟨u, [x], rfl, (ih L u hL).1 hu, List.Sublist.refl _⟩
      · exact ⟨_, [], by simp, (ih L _ hL).1 hu, List.nil_sublist _⟩
    · rintro ⟨l₁, l₂, rfl, h₁, h₂⟩
      rcases List.sublist_cons_iff.1 h₂ with h3 | ⟨r, hr, h4⟩
      · obtain rfl := List.sublist_nil.1 h3
        exact ⟨l₁, (ih L l₁ hL).2 h₁, (hS l₁ x _).2 (Or.inr (by simp))⟩
      · obtain rfl := List.sublist_nil.1 h4
        subst hr
        exact ⟨l₁, (ih L l₁ hL).2 h₁, (hS l₁ x _).2 (Or.inl rfl)⟩

/-- The prelude's `subseq ≜ ⦇[nil, snoc ∪ π₁]⦈` as `Tm.den` reads it. -/
abbrev Tm.subseqSnoc (B : Obj) : Tm (.arr B) (.arr B) :=
  Tm.fold (Tm.ran (Tm.closedNil B)) (Tm.join (Tm.prim (rowOf "snoc")) Tm.outl)

theorem Tm.subseqSnoc_iff {B : Obj} (ρ : Val) (xs ys : List B.El) : (Tm.subseqSnoc B).den ρ xs ys ↔ ys.Sublist xs :=
  foldDen_sublist (filtRanNil ρ _ (Tm.closedNil_iff ρ))
    (fun u x v => by simp only [Tm.den, Prim.den_snoc, Core.Rel.union_apply, Core.Rel.graph]) xs ys

/-- **`subseq`'s text relates an array to its sublists** (`ys` is a sublist of `xs`): the body the prelude elaborates,
    `prelude.subseq.body`, at any objects `σ` (`Tm.instObj`). A law about a call of `subseq` takes
    `(ht : prelude.subseq.body.instObj [.general] [B] = .ok t' := by rfl)` and states the node `Tm.call ks c cv os t'`. -/
theorem Tm.subseqDef_den (ph : List QAtomicType) (σ : List Obj) (ρ : Val)
    {t' : Tm ((Obj.atom .general).arr.inst ph σ) ((Obj.atom .general).arr.inst ph σ)}
    (ht : Rel.Programs.prelude.subseq.body.instObj ph σ = .ok t') (xs ys : Obj.El ((Obj.atom .general).inst ph σ).arr) :
    t'.den ρ xs ys ↔ ys.Sublist xs := by
  obtain rfl := Except.ok.inj ht
  exact Tm.subseqSnoc_iff ρ xs ys

/-- A left fold `loop(T)` whose step is a function `f` of the state and the element is `List.foldl f`. -/
theorem loopDen_foldl {X Y : Obj} {T : _root_.Rel (Obj.El (.prod X Y)) (Obj.El X)} {f : X.El → Y.El → X.El}
    (hT : ∀ s y w, T (s, y) w ↔ w = f s y) (s : X.El) (l : List Y.El) (c : X.El) :
    loopDen T (s, l) c ↔ c = l.foldl f s := by
  rw [loopDen_iff]
  have tk : ∀ t (h : t < l.length), l.take (t + 1) = l.take t ++ [l[t]] := fun t h => by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  have key : ∀ g : Nat → X.El, g 0 = s → (∀ t (ht : t < l.length), T (g t, l[t]'ht) (g (t + 1))) →
      ∀ t, t ≤ l.length → g t = (l.take t).foldl f s := by
    intro g h0 hg t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht
      rw [(hT _ _ _).1 (hg t (by omega)), ih (by omega), tk t (by omega), List.foldl_append]
      rfl
  constructor
  · rintro ⟨g, h0, hg, rfl⟩
    simpa using key g h0 hg _ (Nat.le_refl _)
  · rintro rfl
    refine ⟨fun t => (l.take t).foldl f s, by simp, fun t ht => (hT _ _ _).2 ?_, by simp⟩
    show List.foldl f s (l.take (t + 1)) = f (List.foldl f s (l.take t)) l[t]
    rw [tk t ht, List.foldl_append]
    rfl

/-- `⟨⟨g, nil⟩, h⟩ loop(T) π₂`, a left fold seeded `(g z, [])` over `h z` read at its accumulator, is `List.foldl`:
    the shape of `cpr`, `cpl`, `cpp`, whose state keeps the argument the step reads. -/
theorem loopNil_foldl {Z W C Y : Obj} {T : _root_.Rel (Obj.El (.prod (.prod W (.arr C)) Y)) (Obj.El (.prod W (.arr C)))}
    {f : W.El × List C.El → Y.El → W.El × List C.El} (hT : ∀ s y w, T (s, y) w ↔ w = f s y)
    (g : Z.El → W.El) (h : Z.El → List Y.El) (z : Z.El) (l : List C.El) :
    ((Core.Rel.rpair (Core.Rel.rpair (Core.Rel.graph g) nilDen) (Core.Rel.graph h) ∘r loopDen T) ∘r
      Core.Rel.graph Prod.snd) z l ↔ l = ((h z).foldl f (g z, [])).2 := by
  constructor
  · rintro ⟨b, ⟨⟨⟨u, v⟩, ys⟩, ⟨⟨rfl, rfl⟩, rfl⟩, hX⟩, rfl⟩
    rw [(loopDen_foldl (X := .prod W (.arr C)) hT _ _ _).1 hX]
  · rintro rfl
    exact ⟨_, ⟨((g z, []), h z), ⟨⟨rfl, rfl⟩, rfl⟩, (loopDen_foldl (X := .prod W (.arr C)) hT _ _ _).2 rfl⟩, rfl⟩

/-- `cpr`'s loop, at any step `T` meaning `((a, acc), b) ↦ (a, acc ++ [(a, b)])`, pairs `a` with each element. -/
theorem cprDen_iff {A B : Obj}
    {T : _root_.Rel (Obj.El (.prod (.prod A (.arr (.prod A B))) B)) (Obj.El (.prod A (.arr (.prod A B))))}
    (hT : ∀ s y w, T (s, y) w ↔ w = (s.1, s.2 ++ [(s.1, y)])) (a : A.El) (ys : List B.El)
    (l : List (Obj.prod A B).El) :
    ((Core.Rel.rpair (Core.Rel.rpair (Core.Rel.graph Prod.fst) (nilDen (A := .prod A (.arr B)) (B := .prod A B))) (Core.Rel.graph Prod.snd) ∘r loopDen T) ∘r
      Core.Rel.graph Prod.snd) (a, ys) l ↔ l = ys.map fun b => (a, b) := by
  have hf : ∀ (acc : List (A.prod B).El) (zs : List B.El),
      zs.foldl (fun s y => (s.1, s.2 ++ [(s.1, y)])) (a, acc) = (a, acc ++ zs.map fun b => (a, b)) := by
    intro acc zs
    induction zs generalizing acc with
    | nil => simp
    | cons z zs ih => simp [List.foldl, ih]
  refine (loopNil_foldl (Z := .prod A (.arr B)) hT Prod.fst Prod.snd (a, ys) l).trans ?_
  show l = (ys.foldl _ (a, [])).2 ↔ _
  rw [hf]; simp

/-- `cpl`'s loop, at any step `T` meaning `((b, acc), a) ↦ (b, acc ++ [(a, b)])`, pairs each element with `b`. -/
theorem cplDen_iff {A B : Obj}
    {T : _root_.Rel (Obj.El (.prod (.prod B (.arr (.prod A B))) A)) (Obj.El (.prod B (.arr (.prod A B))))}
    (hT : ∀ s y w, T (s, y) w ↔ w = (s.1, s.2 ++ [(y, s.1)])) (xs : List A.El) (b : B.El)
    (l : List (Obj.prod A B).El) :
    ((Core.Rel.rpair (Core.Rel.rpair (Core.Rel.graph Prod.snd) (nilDen (A := .prod (.arr A) B) (B := .prod A B))) (Core.Rel.graph Prod.fst) ∘r loopDen T) ∘r
      Core.Rel.graph Prod.snd) (xs, b) l ↔ l = xs.map fun a => (a, b) := by
  have hf : ∀ (acc : List (A.prod B).El) (zs : List A.El),
      zs.foldl (fun s y => (s.1, s.2 ++ [(y, s.1)])) (b, acc) = (b, acc ++ zs.map fun a => (a, b)) := by
    intro acc zs
    induction zs generalizing acc with
    | nil => simp
    | cons z zs ih => simp [List.foldl, ih]
  refine (loopNil_foldl (Z := .prod (.arr A) B) hT Prod.snd Prod.fst (xs, b) l).trans ?_
  show l = (xs.foldl _ (b, [])).2 ↔ _
  rw [hf]; simp

/-- `cpp`'s loop, at any step `T` meaning `((ys, acc), a) ↦ (ys, acc ++ ys.map (a, ·))`, is the cartesian product. -/
theorem cppDen_iff {A B : Obj}
    {T : _root_.Rel (Obj.El (.prod (.prod (.arr B) (.arr (.prod A B))) A)) (Obj.El (.prod (.arr B) (.arr (.prod A B))))}
    (hT : ∀ s y w, T (s, y) w ↔ w = (s.1, s.2 ++ s.1.map fun b => (y, b))) (xs : List A.El) (ys : List B.El)
    (l : List (Obj.prod A B).El) :
    ((Core.Rel.rpair (Core.Rel.rpair (Core.Rel.graph Prod.snd) (nilDen (A := .prod (.arr A) (.arr B)) (B := .prod A B))) (Core.Rel.graph Prod.fst) ∘r loopDen T) ∘r
      Core.Rel.graph Prod.snd) (xs, ys) l ↔ l = xs.flatMap fun a => ys.map fun b => (a, b) := by
  have hf : ∀ (acc : List (A.prod B).El) (zs : List A.El),
      zs.foldl (fun s y => (s.1, s.2 ++ s.1.map fun b => (y, b))) (ys, acc) =
        (ys, acc ++ zs.flatMap fun a => ys.map fun b => (a, b)) := by
    intro acc zs
    induction zs generalizing acc with
    | nil => simp
    | cons z zs ih => simp [List.foldl, ih, List.append_assoc]
  refine (loopNil_foldl (Z := .prod (.arr A) (.arr B)) hT Prod.snd Prod.fst (xs, ys) l).trans ?_
  show l = (xs.foldl _ (ys, [])).2 ↔ _
  rw [hf]; simp

/-- The step of `cpr`: `⟨π₁π₁, ⟨π₁π₂, ⟨π₁π₁, π₂⟩⟩snoc⟩` on `((a, acc), b)`. -/
def Tm.cprStep (A B : Obj) : Tm (.prod (.prod A (.arr (.prod A B))) B) (.prod A (.arr (.prod A B))) :=
  Tm.pair (Tm.comp Tm.outl Tm.outl)
    (Tm.comp (Tm.pair (Tm.comp Tm.outl Tm.outr) (Tm.pair (Tm.comp Tm.outl Tm.outl) Tm.outr)) (Tm.prim (rowOf "snoc")))

/-- `cpr ≜ ⟨⟨π₁, nil⟩, π₂⟩ loop(step) π₂` as the program elaborates it. -/
def Tm.cprTm (A B : Obj) : Tm (.prod A (.arr B)) (.arr (.prod A B)) :=
  (((Tm.pair Tm.outl (Tm.nil : Tm (.prod A (.arr B)) (.arr (.prod A B))) :
      Tm (.prod A (.arr B)) (.prod A (.arr (.prod A B)))).pair Tm.outr).comp
    ((Tm.prim (rowOf "loop") : Tm (.prod (.prod A (.arr (.prod A B))) (.arr B)) (.prod A (.arr (.prod A B)))).arg
      (Tm.cprStep A B))).comp Tm.outr

theorem Tm.cprTm_iff {A B : Obj} (ρ : Val) (a : A.El) (ys : List B.El) (l : List (Obj.prod A B).El) :
    (Tm.cprTm A B).den ρ (a, ys) l ↔ l = ys.map fun b => (a, b) := by
  have hT : ∀ s y w, (Tm.cprStep A B).den ρ (s, y) w ↔ w = (s.1, s.2 ++ [(s.1, y)]) := by
    rintro ⟨a, acc⟩ y w
    simp only [Tm.cprStep, Tm.den, Prim.den_snoc, Relation.Comp, Core.Rel.rpair, Core.Rel.graph]
    obtain ⟨w1, w2⟩ := w
    simp [Prod.ext_iff, eq_comm]
  simp only [Tm.cprTm, Tm.den, Tm.argDen, Prim.den_loopRow, Tm.nil, Prim.den_nilRow]
  exact cprDen_iff hT a ys l

/-- **`cpr setify = (𝟙×setify) 𝟙×∋%∋`** at `Λ(∋)`, for any `K` that pairs `a` with each element (`cprDen_iff`). -/
theorem setifyCprList {A B : Obj} {K : _root_.Rel (Obj.El (.prod A (.arr B))) (Obj.El (.arr (.prod A B)))}
    (hK : ∀ a ys l, K (a, ys) l ↔ l = ys.map fun b => (a, b)) :
    K ∘r lamDen (memDen (A := .prod A B)) =
      Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ∘r lamDen (memDen (A := B))) ∘r
        lamDen (A := .prod A (.arr B)) (B := .prod A B)
          (Core.Rel.rpair (Core.Rel.graph Prod.fst) (Core.Rel.graph Prod.snd ∘r memDen (A := B))) := by
  refine Core.Rel.ext fun ⟨a, ys⟩ s => ?_
  refine (exists_congr fun l => and_congr_left' (hK a ys l)).trans ?_
  simp only [exists_eq_left]
  simp only [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, lamDen_iff]
  have hm : ∀ {C : Obj} (l : List C.El) (b : C.El), memDen l b ↔ b ∈ l := fun _ _ => Iff.rfl
  simp only [hm, List.mem_map]
  constructor
  · rintro ⟨hp, hs⟩
    have h1 : ∀ q ∈ s, q.1 = a := fun q hq => by
      obtain ⟨b, -, rfl⟩ := (hs q).1 hq
      rfl
    refine ⟨(a, s.map Prod.snd), ⟨rfl, ys, rfl, ?_, ?_⟩, hp, fun ⟨q1, q2⟩ => ?_⟩
    · refine List.pairwise_map.2 (hp.imp_of_mem fun {x y} hx hy hxy => ?_)
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      have e1 : x1 = a := h1 _ hx
      have e2 : y1 = a := h1 _ hy
      subst e1 e2
      rcases (Obj.lt_prod A B _ _ _ _).1 hxy with h | ⟨-, h⟩
      · exact absurd h (Obj.lt_irrefl _ _)
      · exact h
    · intro b
      simp only [List.mem_map]
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨b', hb', rfl⟩ := (hs q).1 hq
        exact hb'
      · intro hb
        exact ⟨(a, b), (hs _).2 ⟨b, hb, rfl⟩, rfl⟩
    · refine (hs (q1, q2)).trans ?_
      constructor
      · rintro ⟨b, hb, h⟩
        have e := Prod.mk.inj h
        refine ⟨e.1.symm, _, rfl, ?_⟩
        show q2 ∈ s.map Prod.snd
        exact List.mem_map.2 ⟨(a, b), (hs _).2 ⟨b, hb, rfl⟩, e.2⟩
      · rintro ⟨h1', _, rfl, hq⟩
        obtain ⟨r, hr, hr2⟩ := List.mem_map.1 (show q2 ∈ s.map Prod.snd from hq)
        obtain ⟨b, hb, hbr⟩ := (hs r).1 hr
        refine ⟨q2, ?_, Prod.ext h1'.symm rfl⟩
        rw [← hr2, ← hbr]
        exact hb
  · rintro ⟨p, ⟨hp1, t, rfl, hpw, hmem⟩, hs1, hs2⟩
    refine ⟨hs1, fun q => (hs2 q).trans ?_⟩
    obtain ⟨q1, q2⟩ := q
    constructor
    · rintro ⟨h1', _, rfl, hq⟩
      exact ⟨q2, (hmem _).1 hq, Prod.ext (h1'.trans hp1).symm rfl⟩
    · rintro ⟨b, hb, h⟩
      have e := Prod.mk.inj h
      exact ⟨e.1.symm.trans hp1.symm, _, rfl, e.2 ▸ (hmem _).2 hb⟩

/-- The step of `cpl`: `⟨π₁π₁, ⟨π₁π₂, ⟨π₂, π₁π₁⟩⟩snoc⟩` on `((b, acc), a)`. -/
def Tm.cplStep (A B : Obj) : Tm (.prod (.prod B (.arr (.prod A B))) A) (.prod B (.arr (.prod A B))) :=
  Tm.pair (Tm.comp Tm.outl Tm.outl)
    (Tm.comp (Tm.pair (Tm.comp Tm.outl Tm.outr) (Tm.pair Tm.outr (Tm.comp Tm.outl Tm.outl))) (Tm.prim (rowOf "snoc")))

/-- `cpl ≜ ⟨⟨π₂, nil⟩, π₁⟩ loop(step) π₂` as the program elaborates it. -/
def Tm.cplTm (A B : Obj) : Tm (.prod (.arr A) B) (.arr (.prod A B)) :=
  (((Tm.pair Tm.outr (Tm.nil : Tm (.prod (.arr A) B) (.arr (.prod A B))) :
      Tm (.prod (.arr A) B) (.prod B (.arr (.prod A B)))).pair Tm.outl).comp
    ((Tm.prim (rowOf "loop") : Tm (.prod (.prod B (.arr (.prod A B))) (.arr A)) (.prod B (.arr (.prod A B)))).arg
      (Tm.cplStep A B))).comp Tm.outr

theorem Tm.cplTm_iff {A B : Obj} (ρ : Val) (xs : List A.El) (b : B.El) (l : List (Obj.prod A B).El) :
    (Tm.cplTm A B).den ρ (xs, b) l ↔ l = xs.map fun a => (a, b) := by
  have hT : ∀ s y w, (Tm.cplStep A B).den ρ (s, y) w ↔ w = (s.1, s.2 ++ [(y, s.1)]) := by
    rintro ⟨b, acc⟩ y w
    simp only [Tm.cplStep, Tm.den, Prim.den_snoc, Relation.Comp, Core.Rel.rpair, Core.Rel.graph]
    obtain ⟨w1, w2⟩ := w
    simp [Prod.ext_iff, eq_comm]
  simp only [Tm.cplTm, Tm.den, Tm.argDen, Prim.den_loopRow, Tm.nil, Prim.den_nilRow]
  exact cplDen_iff hT xs b l

/-- `setifyCprList` at `cpr`. -/
theorem Tm.setifyCprList_den {A B : Obj} (ρ : Val) :
    (Tm.comp (Tm.cprTm A B) (Tm.lam Tm.mem)).den ρ =
      (Tm.comp (Tm.pair Tm.outl (Tm.comp Tm.outr (Tm.lam Tm.mem)))
        (Tm.lam (Tm.pair Tm.outl (Tm.comp Tm.outr Tm.mem)))).den ρ :=
  setifyCprList (Tm.cprTm_iff ρ)

/-- **`cpl setify = (setify×𝟙) ∋×𝟙%∋`** at `Λ(∋)`, for any `K` that pairs each element with `b` (`cplDen_iff`). -/
theorem setifyCplList {A B : Obj} {K : _root_.Rel (Obj.El (.prod (.arr A) B)) (Obj.El (.arr (.prod A B)))}
    (hK : ∀ xs b l, K (xs, b) l ↔ l = xs.map fun a => (a, b)) :
    K ∘r lamDen (memDen (A := .prod A B)) =
      Core.Rel.rpair (Core.Rel.graph Prod.fst ∘r lamDen (memDen (A := A))) (Core.Rel.graph Prod.snd) ∘r
        lamDen (A := .prod (.arr A) B) (B := .prod A B)
          (Core.Rel.rpair (Core.Rel.graph Prod.fst ∘r memDen (A := A)) (Core.Rel.graph Prod.snd)) := by
  refine Core.Rel.ext fun ⟨xs, b⟩ s => ?_
  refine (exists_congr fun l => and_congr_left' (hK xs b l)).trans ?_
  simp only [exists_eq_left]
  simp only [Relation.Comp, Core.Rel.rpair, Core.Rel.graph, lamDen_iff]
  have hm : ∀ {C : Obj} (l : List C.El) (b : C.El), memDen l b ↔ b ∈ l := fun _ _ => Iff.rfl
  simp only [hm, List.mem_map]
  constructor
  · rintro ⟨hp, hs⟩
    have h1 : ∀ q ∈ s, q.2 = b := fun q hq => by
      obtain ⟨a', -, rfl⟩ := (hs q).1 hq
      rfl
    refine ⟨(s.map Prod.fst, b), ⟨⟨xs, rfl, ?_, ?_⟩, rfl⟩, hp, fun ⟨q1, q2⟩ => ?_⟩
    · refine List.pairwise_map.2 (hp.imp_of_mem fun {x y} hx hy hxy => ?_)
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      have e1 : x2 = b := h1 _ hx
      have e2 : y2 = b := h1 _ hy
      subst e1 e2
      rcases (Obj.lt_prod A B _ _ _ _).1 hxy with h | ⟨-, h⟩
      · exact h
      · exact absurd h (Obj.lt_irrefl _ _)
    · intro a'
      simp only [List.mem_map]
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨a'', ha, rfl⟩ := (hs q).1 hq
        exact ha
      · intro ha
        exact ⟨(a', b), (hs _).2 ⟨a', ha, rfl⟩, rfl⟩
    · refine (hs (q1, q2)).trans ?_
      constructor
      · rintro ⟨a', ha, h⟩
        have e := Prod.mk.inj h
        refine ⟨⟨_, rfl, ?_⟩, e.2.symm⟩
        show q1 ∈ s.map Prod.fst
        exact List.mem_map.2 ⟨(a', b), (hs _).2 ⟨a', ha, rfl⟩, e.1⟩
      · rintro ⟨⟨_, rfl, hq⟩, h2⟩
        obtain ⟨r, hr, hr2⟩ := List.mem_map.1 (show q1 ∈ s.map Prod.fst from hq)
        obtain ⟨a', ha, hbr⟩ := (hs r).1 hr
        refine ⟨q1, ?_, Prod.ext rfl h2.symm⟩
        rw [← hr2, ← hbr]
        exact ha
  · rintro ⟨p, ⟨⟨_, rfl, hpw, hmem⟩, hp2⟩, hs1, hs2⟩
    refine ⟨hs1, fun q => (hs2 q).trans ?_⟩
    obtain ⟨q1, q2⟩ := q
    constructor
    · rintro ⟨⟨_, rfl, hq⟩, h2⟩
      exact ⟨q1, (hmem _).1 hq, Prod.ext rfl (h2.trans hp2).symm⟩
    · rintro ⟨a', ha, h⟩
      have e := Prod.mk.inj h
      exact ⟨⟨_, rfl, e.1 ▸ (hmem _).2 ha⟩, e.2.symm.trans hp2.symm⟩

/-- The step of `cpp`: `⟨π₁π₁, ⟨π₁π₂, ⟨π₂, π₁π₁⟩cpr⟩cat⟩` on `((y, acc), a)`. -/
def Tm.cppStep (A B : Obj) : Tm (.prod (.prod (.arr B) (.arr (.prod A B))) A) (.prod (.arr B) (.arr (.prod A B))) :=
  Tm.pair (Tm.comp Tm.outl Tm.outl)
    (Tm.comp (Tm.pair (Tm.comp Tm.outl Tm.outr) (Tm.comp (Tm.pair Tm.outr (Tm.comp Tm.outl Tm.outl)) (Tm.cprTm A B)))
      (Tm.prim (rowOf "cat")))

/-- `cpp ≜ ⟨⟨π₂, nil⟩, π₁⟩ loop(step) π₂` as the program elaborates it. -/
def Tm.cppTm (A B : Obj) : Tm (.prod (.arr A) (.arr B)) (.arr (.prod A B)) :=
  (((Tm.pair Tm.outr (Tm.nil : Tm (.prod (.arr A) (.arr B)) (.arr (.prod A B))) :
      Tm (.prod (.arr A) (.arr B)) (.prod (.arr B) (.arr (.prod A B)))).pair Tm.outl).comp
    ((Tm.prim (rowOf "loop") : Tm (.prod (.prod (.arr B) (.arr (.prod A B))) (.arr A))
        (.prod (.arr B) (.arr (.prod A B)))).arg (Tm.cppStep A B))).comp Tm.outr

theorem Tm.cppTm_iff {A B : Obj} (ρ : Val) (xs : List A.El) (ys : List B.El) (l : List (Obj.prod A B).El) :
    (Tm.cppTm A B).den ρ (xs, ys) l ↔ l = xs.flatMap fun a => ys.map fun b => (a, b) := by
  have hT : ∀ s y w, (Tm.cppStep A B).den ρ (s, y) w ↔ w = (s.1, s.2 ++ s.1.map fun b => (y, b)) := by
    rintro ⟨ys', acc⟩ a w
    simp only [Tm.cppStep, Tm.den, Prim.den_cat, Relation.Comp, Core.Rel.rpair, Core.Rel.graph]
    obtain ⟨w1, w2⟩ := w
    simp [Prod.ext_iff, eq_comm]
    intro h
    subst h
    refine ⟨fun ⟨b, hb, h⟩ => (Tm.cprTm_iff ρ _ _ _).1 hb ▸ h, fun h => ⟨_, (Tm.cprTm_iff ρ _ _ _).2 rfl, h⟩⟩
  simp only [Tm.cppTm, Tm.den, Tm.argDen, Prim.den_loopRow, Tm.nil, Prim.den_nilRow]
  exact cppDen_iff hT xs ys l

/-- `setifyCplList` at `cpl`. -/
theorem Tm.setifyCplList_den {A B : Obj} (ρ : Val) :
    (Tm.comp (Tm.cplTm A B) (Tm.lam Tm.mem)).den ρ =
      (Tm.comp (Tm.pair (Tm.comp Tm.outl (Tm.lam Tm.mem)) Tm.outr)
        (Tm.lam (Tm.pair (Tm.comp Tm.outl Tm.mem) Tm.outr))).den ρ :=
  setifyCplList (Tm.cplTm_iff ρ)

/-- **`cpp setify = (setify×setify) ∋×∋%∋`** at `Λ(∋)`, `U`, `V` the two `Λ(∋)` with a set at every point
    (`Λ(∋)` has none where two elements of a general atom type tie in `Obj.lt`, so the empty list on one side
    does not give a set for the other). -/
theorem Tm.setifyCppList_den {A B : Obj} {U : Tm (.arr A) (.arr A)} {V : Tm (.arr B) (.arr B)} (ρ : Val)
    (hU : U.den ρ = (Tm.lam Tm.mem).den ρ) (hV : V.den ρ = (Tm.lam Tm.mem).den ρ)
    (tU : ∀ xs, ∃ t, U.den ρ xs t) (tV : ∀ ys, ∃ u, V.den ρ ys u) :
    (Tm.comp (Tm.cppTm A B) (Tm.lam Tm.mem)).den ρ =
      (Tm.comp (Tm.pair (Tm.comp Tm.outl U) (Tm.comp Tm.outr V))
        (Tm.lam (Tm.pair (Tm.comp Tm.outl Tm.mem) (Tm.comp Tm.outr Tm.mem)))).den ρ := by
  refine Core.Rel.ext fun ⟨xs, ys⟩ s => ?_
  change (∃ l, (Tm.cppTm A B).den ρ (xs, ys) l ∧ (Tm.lam (Tm.mem : Tm (.arr (.prod A B)) (.prod A B))).den ρ l s) ↔
    ∃ p, (Tm.pair (Tm.comp Tm.outl U) (Tm.comp Tm.outr V) : Tm (.prod (.arr A) (.arr B)) (.prod (.arr A) (.arr B))).den ρ
        (xs, ys) p ∧
      (Tm.lam (Tm.pair (Tm.comp Tm.outl Tm.mem) (Tm.comp Tm.outr Tm.mem) :
        Tm (.prod (.arr A) (.arr B)) (.prod A B))).den ρ p s
  refine (exists_congr fun l => and_congr_left' (Tm.cppTm_iff ρ xs ys l)).trans ?_
  simp only [exists_eq_left]
  simp only [Tm.den, Relation.Comp, Core.Rel.rpair, Core.Rel.graph, lamDen_iff, hU, hV]
  have hm : ∀ {C : Obj} (l : List C.El) (b : C.El), memDen l b ↔ b ∈ l := fun _ _ => Iff.rfl
  simp only [hm, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨hp, hs⟩
    obtain ⟨t, ht⟩ := tU xs
    obtain ⟨u, hu⟩ := tV ys
    rw [hU] at ht
    rw [hV] at hu
    simp only [Tm.den, lamDen_iff, hm] at ht hu
    refine ⟨(t, u), ⟨⟨xs, rfl, ht⟩, ys, rfl, hu⟩, hp, fun q => (hs q).trans ?_⟩
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨⟨_, rfl, (ht.2 _).2 ha⟩, _, rfl, (hu.2 _).2 hb⟩
    · rintro ⟨⟨_, rfl, h1⟩, _, rfl, h2⟩
      exact ⟨q.1, (ht.2 _).1 h1, q.2, (hu.2 _).1 h2, rfl⟩
  · rintro ⟨⟨t, u⟩, ⟨⟨_, rfl, htp, ht⟩, _, rfl, hup, hu⟩, hs1, hs2⟩
    refine ⟨hs1, fun q => (hs2 q).trans ?_⟩
    constructor
    · rintro ⟨⟨_, rfl, h1⟩, _, rfl, h2⟩
      exact ⟨q.1, (ht _).1 h1, q.2, (hu _).1 h2, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨⟨_, rfl, (ht _).2 ha⟩, _, rfl, (hu _).2 hb⟩

/-- **`subseq = ⦇[nil, cons ∪ π₂]⦈ʳ`** (`subseq_cata`): the prelude's snoc fold and the cons fold both relate an array
    to its sublists. -/
theorem Tm.subseqCata_den {B : Obj} {t' : Tm (.arr B) (.arr B)}
    (ht : Rel.Programs.prelude.subseq.body.instObj [.general] [B] = .ok t' := by rfl) (ρ : Val) :
    Tm.den ρ (Tm.call [] `Rel.Programs.prelude.subseq (some `Rel.Programs.prelude.subseq.conv) [B] t') =
      Tm.den ρ (Tm.subseqC B) := by
  apply Core.Rel.ext
  intro xs ys
  refine (Tm.subseqDef_den [.general] [B] _ ht xs ys).trans ?_
  exact (foldrDen_sublist (filtRanNil ρ _ (Tm.closedNil_iff ρ)) (fun x u v => Tm.subseqStep_iff ρ x u v) xs ys).symm

/-- `Λ(graph f ≫ G) = graph f ≫ Λ(G)`: a map in front of a relation moves out of `Λ`. -/
theorem lamDen_graph_comp {Y Y' C : Obj} (f : Y'.El → Y.El) (G : _root_.Rel Y.El C.El) :
    lamDen (Core.Rel.graph f ∘r G) = Core.Rel.graph f ∘r lamDen G :=
  Core.Rel.ext fun y l => by
    simp only [lamDen_iff, Relation.Comp, Core.Rel.graph, exists_eq_left]

/-- `Tm.setLam_transfer` on relations: `K Λ(∋) = P Λ(G)`, `P' graph f = P`, `G' = graph f G` give
    `K Λ(∋) elems° = P' Λ(G') elems°`. -/
theorem setLamDen_transfer {X Y Y' C : Obj} {K : _root_.Rel X.El (Obj.El (.arr C))} {P : _root_.Rel X.El Y.El}
    {G : _root_.Rel Y.El C.El} {P' : _root_.Rel X.El Y'.El} {G' : _root_.Rel Y'.El C.El} (f : Y'.El → Y.El)
    (h : K ∘r lamDen (memDen (A := C)) = P ∘r lamDen G) (hP : P' ∘r Core.Rel.graph f = P)
    (hG : G' = Core.Rel.graph f ∘r G) :
    K ∘r (lamDen (memDen (A := C)) ∘r elemsDen°) = P' ∘r (lamDen G' ∘r elemsDen°) := by
  rw [← Relation.comp_assoc, h, hG, lamDen_graph_comp, ← hP]
  simp only [Relation.comp_assoc]

/-- The set form of a `setify` law `K Λ(∋) = P Λ(G)` (`K`, `P` read lists): when `P' graph f = P` and
    `G' = graph f G` (`f` reads a set as its `elems`), `K Λ(∋) elems° = P' Λ(G') elems°`. -/
theorem Tm.setLam_transfer {X Y Y' C : Obj} {K : Tm X (.arr C)} {P : Tm X Y} {G : Tm Y C} {P' : Tm X Y'}
    {G' : Tm Y' C} (ρ : Val) (f : Y'.El → Y.El) (h : (Tm.comp K (Tm.lam Tm.mem)).den ρ = (Tm.comp P G.lam).den ρ)
    (hP : P'.den ρ ∘r Core.Rel.graph f = P.den ρ) (hG : G'.den ρ = Core.Rel.graph f ∘r G.den ρ) :
    (Tm.comp K (Tm.mem (B := C)).setLam).den ρ = (Tm.comp P' G'.setLam).den ρ := by
  simp only [Tm.setLam, Tm.toSet, Tm.den, Prim.den_setify, lamDen_setify] at h ⊢
  exact setLamDen_transfer f h hP hG

/-- **`cpr setify = (𝟙×setify) Λ(𝟙×∋)`** on `P(B)`: `setifyCprList`, read through `elems`. -/
theorem Tm.setifyCpr_den {A B : Obj} (ρ : Val) :
    (Tm.comp (Tm.cprTm A B) (Tm.mem (B := .prod A B)).setLam).den ρ =
      (Tm.comp (Tm.pair Tm.outl (Tm.comp Tm.outr (Tm.mem (B := B)).setLam))
        (Tm.pair Tm.outl (Tm.comp Tm.outr (Tm.setMem B))).setLam).den ρ :=
  Tm.setLam_transfer ρ (fun p => (p.1, p.2.1)) (Tm.setifyCprList_den ρ)
    (Core.Rel.ext fun _ y => by
      simp only [Tm.setLam, Tm.toSet_iff, Tm.den, Relation.Comp, Core.Rel.rpair, Core.Rel.graph, exists_eq_left]
      exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun ⟨h1, h2⟩ => ⟨(y.1, B.setOf y.2 ((lamDen_iff _ _ _).1 h2).1), ⟨h1, h2⟩, rfl⟩⟩)
    (Core.Rel.ext fun _ _ => by
      simp only [Tm.setMem, Tm.den, Prim.den_elemsRow, elemsDen, Relation.Comp, Core.Rel.rpair, Core.Rel.graph,
        exists_eq_left])

/-- **`cpl setify = (setify×𝟙) Λ(∋×𝟙)`** on `P(A)`: `setifyCplList`, read through `elems`. -/
theorem Tm.setifyCpl_den {A B : Obj} (ρ : Val) :
    (Tm.comp (Tm.cplTm A B) (Tm.mem (B := .prod A B)).setLam).den ρ =
      (Tm.comp (Tm.pair (Tm.comp Tm.outl (Tm.mem (B := A)).setLam) Tm.outr)
        (Tm.pair (Tm.comp Tm.outl (Tm.setMem A)) Tm.outr).setLam).den ρ :=
  Tm.setLam_transfer ρ (fun p => (p.1.1, p.2)) (Tm.setifyCplList_den ρ)
    (Core.Rel.ext fun _ y => by
      simp only [Tm.setLam, Tm.toSet_iff, Tm.den, Relation.Comp, Core.Rel.rpair, Core.Rel.graph, exists_eq_left]
      exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun ⟨h1, h2⟩ => ⟨(A.setOf y.1 ((lamDen_iff _ _ _).1 h1).1, y.2), ⟨h1, h2⟩, rfl⟩⟩)
    (Core.Rel.ext fun _ _ => by
      simp only [Tm.setMem, Tm.den, Prim.den_elemsRow, elemsDen, Relation.Comp, Core.Rel.rpair, Core.Rel.graph,
        exists_eq_left])

/-- **`cpp setify = (setify×setify) Λ(∋×∋)`** on `P(A)`, `P(B)`, with `U`, `V` the two `setify`s and their premises
    `dom(U) = 𝟙`, `dom(V) = 𝟙`: `Tm.setifyCppList_den`, read through `elems`. -/
theorem Tm.setifyCpp_den {A B : Obj} {U : Tm (.arr A) (.set A)} {V : Tm (.arr B) (.set B)} (ρ : Val)
    (hU : U.den ρ = (Tm.mem (B := A)).setLam.den ρ) (hV : V.den ρ = (Tm.mem (B := B)).setLam.den ρ)
    (hdU : (Tm.dom U).den ρ = (Tm.id (A := .arr A)).den ρ) (hdV : (Tm.dom V).den ρ = (Tm.id (A := .arr B)).den ρ) :
    (Tm.comp (Tm.cppTm A B) (Tm.mem (B := .prod A B)).setLam).den ρ =
      (Tm.comp (Tm.pair (Tm.comp Tm.outl U) (Tm.comp Tm.outr V))
        (Tm.pair (Tm.comp Tm.outl (Tm.setMem A)) (Tm.comp Tm.outr (Tm.setMem B))).setLam).den ρ :=
  Tm.setLam_transfer ρ (fun p => (p.1.1, p.2.1))
    (Tm.setifyCppList_den (U := Tm.lam Tm.mem) (V := Tm.lam Tm.mem) ρ rfl rfl
      (fun xs => let ⟨s, hs⟩ := Tm.entire_of_dom hdU xs; ⟨s.1, (Tm.toSet_iff ρ _ xs s).1 (hU ▸ hs)⟩)
      (fun ys => let ⟨s, hs⟩ := Tm.entire_of_dom hdV ys; ⟨s.1, (Tm.toSet_iff ρ _ ys s).1 (hV ▸ hs)⟩))
    (Core.Rel.ext fun _ y => by
      simp only [Tm.den, hU, hV, Tm.setLam, Tm.toSet_iff, Relation.Comp, Core.Rel.rpair, Core.Rel.graph, exists_eq_left]
      exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun ⟨h1, h2⟩ => ⟨(A.setOf y.1 ((lamDen_iff _ _ _).1 h1).1,
        B.setOf y.2 ((lamDen_iff _ _ _).1 h2).1), ⟨h1, h2⟩, rfl⟩⟩)
    (Core.Rel.ext fun _ _ => by
      simp only [Tm.setMem, Tm.den, Prim.den_elemsRow, elemsDen, Relation.Comp, Core.Rel.rpair, Core.Rel.graph,
        exists_eq_left])

end Rel.Lang
