module


 public import Rel.Lang.Den
public import Rel.Lang.Laws.NextGreater public meta import Rel.Lang.Laws.NextGreater

@[expose] public section

/-! B&dM's greedy theorem for a right fold: `(𝟙÷∋)E(⦇[e, S]⦈ʳ)est(R) = ⦇[(𝟙÷∋)E(e)est(R), (𝟙÷∋)E(S)est(R)]⦈ʳ`.
The `R`-extreme of all fold results is the fold of the `R`-extreme at each step.

Path: `R = ≥`, `S(x, u) = {0, x+u}`, `u* = 5` the largest value of the fold over `xs`, `u = 3` another. `S(x, 3) = {0, x+3}`
is dominated by `S(x, 5) = {0, x+5}` (`S` monotone: `u* ≥ u` gives `x+5 ≥ x+3`), so the largest of all results of
`x :: xs` is the largest of `S(x, u*)`, which is `S'(x, u*)` for `u*` the one value `⦇S'⦈` holds over `xs`.
General, on the inputs a tail-closed coreflexive `G` admits: `R` a total order on a carrier holding their fold values,
`S` monotone in its second argument on `R` between those values, every image `Λ(S)` and `Λ(⦇S⦈ʳ)` an array. -/

namespace Rel.Lang
open scoped Rel.Core.Rel Classical
open Rel.Core.Rel hiding inl inr junc

variable {E V : Obj}

/-- `w` is the `R`-extreme of the set `T`: in it, and `R`-above every other member (`estDen`'s test). -/
def Extr (R : _root_.Rel (Obj.El V) (Obj.El V)) (T : Obj.El V → Prop) (w : Obj.El V) : Prop :=
  T w ∧ ∀ c, T c → c ≠ w → R w c

/-- `est(R)` on the array of `Λ(X)` picks the `R`-extreme of the image of `X`. -/
theorem estDen_lam {A : Obj} (TQ : _root_.Rel (Obj.El (.prod V V)) (Obj.El (.prod V V)))
    {X : _root_.Rel (Obj.El A) (Obj.El V)} {a : Obj.El A} {ys : Obj.El (.arr V)} (h : lamDen X a ys) (w : Obj.El V) :
    estDen TQ ys w ↔ Extr (qtDen TQ) (X a) w := by
  obtain ⟨-, hm⟩ := (lamDen_iff _ _ _).1 h
  rw [estDen_iff]
  refine ⟨fun ⟨hw, hn⟩ => ⟨(hm w).1 hw, fun c hc hne => ?_⟩, fun ⟨hw, hn⟩ => ⟨(hm w).2 hw, ?_⟩⟩
  · exact (qtDen_iff TQ w c).2 (Classical.byContradiction fun hq => hn ⟨c, (hm c).2 hc, hne, hq⟩)
  · rintro ⟨c, hc, hne, hq⟩
    exact hq ((qtDen_iff TQ w c).1 (hn c ((hm c).1 hc) hne))

/-- A non-empty list inside the carrier `U` has an `R`-extreme member when `R` is a total preorder on `U`. -/
theorem exists_ext {R : _root_.Rel (Obj.El V) (Obj.El V)} (U : V.El → Prop) (ht : ∀ b c, U b → U c → R b c ∨ R c b)
    (htr : ∀ b c d, U b → U c → U d → R b c → R c d → R b d) :
    ∀ L : List V.El, (∀ c ∈ L, U c) → L ≠ [] → ∃ u ∈ L, ∀ c ∈ L, c ≠ u → R u c
  | [], _, h => absurd rfl h
  | [a], _, _ => ⟨a, by simp, fun c hc hne => absurd (List.mem_singleton.1 hc) hne⟩
  | a :: b :: L, hU, _ => by
    obtain ⟨u, hu, hmax⟩ := exists_ext U ht htr (b :: L) (fun c hc => hU c (List.mem_cons_of_mem _ hc)) (by simp)
    have hUu := hU u (List.mem_cons_of_mem _ hu)
    rcases ht a u (hU a (by simp)) hUu with h | h
    · refine ⟨a, by simp, fun c hc hne => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd rfl hne
      · by_cases e : c = u
        · exact e ▸ h
        · exact htr _ _ _ (hU a (by simp)) hUu (hU c (List.mem_cons_of_mem _ hc)) h (hmax c hc e)
    · refine ⟨u, List.mem_cons_of_mem _ hu, fun c hc hne => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h
      · exact hmax c hc hne

/-- The one step, for either fold direction: the extreme of the step images `St(u, ·)` of the members `u` of `F` is
    the extreme of the step from an extreme member. `R` is a total order only on the carrier `U`, which holds `F` and
    the step images; the steps from an extreme member dominate every other step (`hmono`), which is all both
    directions use: `u ∈ F` merely below another member is never asked. -/
theorem ext_step {R : _root_.Rel (Obj.El V) (Obj.El V)} (U : V.El → Prop) (ht : ∀ b c, U b → U c → R b c ∨ R c b)
    (htr : ∀ b c d, U b → U c → U d → R b c → R c d → R b d) (has : ∀ b c, U b → U c → R b c → R c b → b = c)
    (St : V.El → V.El → Prop) (F : Obj.El V → Prop)
    (hFU : ∀ u, F u → U u) (hSU : ∀ u c, F u → St u c → U c)
    (hmono : ∀ u u' c, Extr R F u → F u' → R u u' → St u' c → ∃ c', St u c' ∧ R c' c)
    (hFL : ∃ L : List V.El, L.Pairwise V.lt ∧ ∀ c, c ∈ L ↔ F c) (w : V.El) :
    Extr R (fun c => ∃ u, F u ∧ St u c) w ↔ ∃ u, Extr R F u ∧ Extr R (St u) w := by
  constructor
  · rintro ⟨⟨u0, hu0, hw0⟩, hn⟩
    obtain ⟨L, -, hL⟩ := hFL
    obtain ⟨u, huL, hmax⟩ := exists_ext U ht htr L (fun c hc => hFU c ((hL c).1 hc))
      (List.ne_nil_of_mem ((hL u0).2 hu0))
    have hu : F u := (hL u).1 huL
    have hext : Extr R F u := ⟨hu, fun c hc hne => hmax c ((hL c).2 hc) hne⟩
    have hRu : R u u0 := by
      by_cases e : u0 = u
      · subst e; exact (ht u0 u0 (hFU _ hu0) (hFU _ hu0)).elim id id
      · exact hmax u0 ((hL u0).2 hu0) e
    obtain ⟨c', hc', hRc⟩ := hmono u u0 w hext hu0 hRu hw0
    have hcw : c' = w := by
      by_cases e : c' = w
      · exact e
      · exact has _ _ (hSU _ _ hu0 hw0) (hSU _ _ hu hc') (hn c' ⟨u, hu, hc'⟩ e) hRc |>.symm
    subst hcw
    exact ⟨u, hext, hc', fun c hc hne => hn c ⟨u, hu, hc⟩ hne⟩
  · rintro ⟨u, ⟨hu, hmax⟩, hw, hn⟩
    refine ⟨⟨u, hu, hw⟩, fun c ⟨u', hu', hc⟩ hne => ?_⟩
    by_cases e : u' = u
    · subst e; exact hn c hc hne
    · obtain ⟨c', hc', hRc⟩ := hmono u u' c ⟨hu, hmax⟩ hu' (hmax u' hu' e) hc
      by_cases e' : c' = w
      · rw [← e']; exact hRc
      · exact htr _ _ _ (hSU _ _ hu hw) (hSU _ _ hu hc') (hSU _ _ hu' hc) (hn c' hc' e') hRc

/-- **Greedy fold** at `Tm.den`'s relations, on the inputs a coreflexive guard `G` admits:
    `G Λ(⦇Te, TS⦈ʳ) est(R) = G ⦇Te', Λ(TS) est(R)⦈ʳ`. `G` is closed under tail (`hGt`); `R = qtDen TQ` is a total order
    on a carrier `U` (`ht`, `htr`, `has`) that holds every fold value of a guarded input (`hU`); the steps `TS(x, ·)` from the
    `R`-extreme fold value of `xs` dominate those from every other (`hmono`) whenever `x :: xs` is guarded; the images of `TS` and of the fold on guarded
    inputs are arrays (`hS`, `hF`); the new seed `Te'` is the `R`-extreme of the old one (`hZ`).
    Path: Mss's `+` has no value past 20, so `S(15, 15) = {0}` is not above `S(15, 0) ∋ 15`; but an `xs` with prefix sum
    15 under `x = 15` has segment sum 30, so `G = safe` rejects `15 :: xs` and `hmono` is never asked there. -/
theorem greedyFold_den (Te Te' : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod E V)) (Obj.El V))
    (TQ : _root_.Rel (Obj.El (.prod V V)) (Obj.El (.prod V V))) (U : V.El → Prop)
    (G : _root_.Rel (Obj.El (.arr E)) (Obj.El (.arr E))) (hG : ∀ a b, G a b → a = b)
    (hGt : ∀ x xs, G (x :: xs) (x :: xs) → G xs xs)
    (ht : ∀ b c, U b → U c → qtDen TQ b c ∨ qtDen TQ c b)
    (htr : ∀ b c d, U b → U c → U d → qtDen TQ b c → qtDen TQ c d → qtDen TQ b d)
    (has : ∀ b c, U b → U c → qtDen TQ b c → qtDen TQ c b → b = c)
    (hU : ∀ xs, G xs xs → ∀ u, foldrDen Te TS xs u → U u)
    (hmono : ∀ x xs, G (x :: xs) (x :: xs) → ∀ u u' c, Extr (qtDen TQ) (foldrDen Te TS xs) u →
      foldrDen Te TS xs u' → qtDen TQ u u' → TS (x, u') c → ∃ c', TS (x, u) c' ∧ qtDen TQ c' c)
    (hS : ∀ p, ∃ ys, lamDen TS p ys) (hF : ∀ xs, G xs xs → ∃ ys, lamDen (foldrDen Te TS) xs ys)
    (hZ : ∀ w, (∃ a, Te' a w) ↔ Extr (qtDen TQ) (fun v => ∃ a, Te a v) w) :
    G ≫ (lamDen (foldrDen Te TS) ≫ estDen TQ) = G ≫ foldrDen Te' (lamDen TS ≫ estDen TQ) := by
  have key : ∀ xs w, G xs xs → ((lamDen (foldrDen Te TS) ≫ estDen TQ) xs w ↔ Extr (qtDen TQ) (foldrDen Te TS xs) w) :=
    fun xs w hg => ⟨fun ⟨ys, h1, h2⟩ => (estDen_lam TQ h1 w).1 h2, fun h =>
      let ⟨ys, hy⟩ := hF xs hg; ⟨ys, hy, (estDen_lam TQ hy w).2 h⟩⟩
  have keyS : ∀ p c, (lamDen TS ≫ estDen TQ) p c ↔ Extr (qtDen TQ) (TS p) c := fun p c =>
    ⟨fun ⟨ys, h1, h2⟩ => (estDen_lam TQ h1 c).1 h2, fun h =>
      let ⟨ys, hy⟩ := hS p; ⟨ys, hy, (estDen_lam TQ hy c).2 h⟩⟩
  have main : ∀ xs, G xs xs → ∀ w,
      foldrDen Te' (lamDen TS ≫ estDen TQ) xs w ↔ Extr (qtDen TQ) (foldrDen Te TS xs) w := by
    intro xs
    induction xs with
    | nil =>
      intro _ w
      rw [foldrDen_empty, hZ]
      simp only [Extr, foldrDen_empty Te TS]
    | cons x xs ih =>
      intro hg w
      have hg' := hGt x xs hg
      have hset : foldrDen Te TS (x :: xs) = fun c => ∃ u, foldrDen Te TS xs u ∧ TS (x, u) c :=
        funext fun c => propext (foldrDen_cons _ _ _ _ _)
      rw [foldrDen_cons, hset, ext_step U ht htr has (fun u => TS (x, u)) _ (hU xs hg')
        (fun u c hu hc => hU _ hg c ((foldrDen_cons _ _ _ _ _).2 ⟨u, hu, hc⟩)) (hmono x xs hg) (by
          obtain ⟨L, hL⟩ := hF xs hg'
          exact ⟨L, (lamDen_iff _ _ _).1 hL |>.1, fun c => ((lamDen_iff _ _ _).1 hL).2 c⟩) w]
      exact exists_congr fun u => and_congr (ih hg' u) (keyS _ _)
  funext xs w
  refine propext ⟨fun ⟨b, hb, h⟩ => ?_, fun ⟨b, hb, h⟩ => ?_⟩
  · obtain rfl := hG _ _ hb; exact ⟨xs, hb, (main xs hb w).2 ((key xs w hb).1 h)⟩
  · obtain rfl := hG _ _ hb; exact ⟨xs, hb, (key xs w hb).2 ((main xs hb w).1 h)⟩

/-- The left fold of the step extremes is the extreme of the left fold, on the inputs `G` admits (closed under
    dropping the last element, `hGi`): `Te'`, `T'` pick the `R`-extreme of the seed and of each step image (`hZ`, `hT`);
    `R` a total order on a carrier `U` holding the fold values; the steps from the extreme dominate (`hmono`); the fold
    values of a guarded input are a finite set (`hF`). The induction under `greedyFoldL_den` and `Prog.greedyFoldL`. -/
theorem foldDen_extr {R : _root_.Rel (Obj.El V) (Obj.El V)} (Te Te' : _root_.Rel (Obj.El V) (Obj.El V))
    (TS T' : _root_.Rel (Obj.El (.prod V E)) (Obj.El V)) (U : V.El → Prop) (G : List E.El → Prop)
    (hGi : ∀ xs x, G (xs ++ [x]) → G xs) (ht : ∀ b c, U b → U c → R b c ∨ R c b)
    (htr : ∀ b c d, U b → U c → U d → R b c → R c d → R b d) (has : ∀ b c, U b → U c → R b c → R c b → b = c)
    (hU : ∀ xs, G xs → ∀ u, foldDen Te TS xs u → U u)
    (hmono : ∀ xs x, G (xs ++ [x]) → ∀ u u' c, Extr R (foldDen Te TS xs) u →
      foldDen Te TS xs u' → R u u' → TS (u', x) c → ∃ c', TS (u, x) c' ∧ R c' c)
    (hF : ∀ xs, G xs → ∃ L : List V.El, L.Pairwise V.lt ∧ ∀ c, c ∈ L ↔ foldDen Te TS xs c)
    (hT : ∀ p c, T' p c ↔ Extr R (TS p) c) (hZ : ∀ w, (∃ a, Te' a w) ↔ Extr R (fun v => ∃ a, Te a v) w) :
    ∀ xs, G xs → ∀ w, foldDen Te' T' xs w ↔ Extr R (foldDen Te TS xs) w := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro _ w
    rw [foldDen_empty, hZ]
    simp only [Extr, foldDen_empty Te TS]
  | append_singleton xs x ih =>
    intro hg w
    have hg' := hGi xs x hg
    have hset : foldDen Te TS (xs ++ [x]) = fun c => ∃ u, foldDen Te TS xs u ∧ TS (u, x) c :=
      funext fun c => propext (foldDen_snoc _ _ _ _ _)
    rw [foldDen_snoc, hset, ext_step U ht htr has (fun u => TS (u, x)) _ (hU xs hg')
      (fun u c hu hc => hU _ hg c ((foldDen_snoc _ _ _ _ _).2 ⟨u, hu, hc⟩)) (hmono xs x hg) (hF xs hg') w]
    exact exists_congr fun u => and_congr (ih hg' u) (hT _ _)

/-- **Greedy fold** for the left fold `⦇e, S⦈` (B&dM's greedy theorem on snoc lists), as `greedyFold_den`:
    `G Λ(⦇Te, TS⦈) est(R) = G ⦇Te', Λ(TS) est(R)⦈`. `G` is closed under dropping the last element (`hGi`); the steps
    `TS(·, x)` from the `R`-extreme fold value of `xs` dominate those from every other one when `xs ++ [x]` is guarded
    (`hmono`): a left fold whose step needs the rest of the input reads it from `x`, never from `G`. -/
theorem greedyFoldL_den (Te Te' : _root_.Rel (Obj.El V) (Obj.El V)) (TS : _root_.Rel (Obj.El (.prod V E)) (Obj.El V))
    (TQ : _root_.Rel (Obj.El (.prod V V)) (Obj.El (.prod V V))) (U : V.El → Prop)
    (G : _root_.Rel (Obj.El (.arr E)) (Obj.El (.arr E))) (hG : ∀ a b, G a b → a = b)
    (hGi : ∀ xs x, G (xs ++ [x]) (xs ++ [x]) → G xs xs)
    (ht : ∀ b c, U b → U c → qtDen TQ b c ∨ qtDen TQ c b)
    (htr : ∀ b c d, U b → U c → U d → qtDen TQ b c → qtDen TQ c d → qtDen TQ b d)
    (has : ∀ b c, U b → U c → qtDen TQ b c → qtDen TQ c b → b = c)
    (hU : ∀ xs, G xs xs → ∀ u, foldDen Te TS xs u → U u)
    (hmono : ∀ xs x, G (xs ++ [x]) (xs ++ [x]) → ∀ u u' c, Extr (qtDen TQ) (foldDen Te TS xs) u →
      foldDen Te TS xs u' → qtDen TQ u u' → TS (u', x) c → ∃ c', TS (u, x) c' ∧ qtDen TQ c' c)
    (hS : ∀ p, ∃ ys, lamDen TS p ys) (hF : ∀ xs, G xs xs → ∃ ys, lamDen (foldDen Te TS) xs ys)
    (hZ : ∀ w, (∃ a, Te' a w) ↔ Extr (qtDen TQ) (fun v => ∃ a, Te a v) w) :
    G ≫ (lamDen (foldDen Te TS) ≫ estDen TQ) = G ≫ foldDen Te' (lamDen TS ≫ estDen TQ) := by
  have key : ∀ xs w, G xs xs → ((lamDen (foldDen Te TS) ≫ estDen TQ) xs w ↔ Extr (qtDen TQ) (foldDen Te TS xs) w) :=
    fun xs w hg => ⟨fun ⟨ys, h1, h2⟩ => (estDen_lam TQ h1 w).1 h2, fun h =>
      let ⟨ys, hy⟩ := hF xs hg; ⟨ys, hy, (estDen_lam TQ hy w).2 h⟩⟩
  have keyS : ∀ p c, (lamDen TS ≫ estDen TQ) p c ↔ Extr (qtDen TQ) (TS p) c := fun p c =>
    ⟨fun ⟨ys, h1, h2⟩ => (estDen_lam TQ h1 c).1 h2, fun h =>
      let ⟨ys, hy⟩ := hS p; ⟨ys, hy, (estDen_lam TQ hy c).2 h⟩⟩
  have main : ∀ xs, G xs xs → ∀ w,
      foldDen Te' (lamDen TS ≫ estDen TQ) xs w ↔ Extr (qtDen TQ) (foldDen Te TS xs) w :=
    foldDen_extr Te Te' TS _ U (fun xs => G xs xs) hGi ht htr has hU hmono (fun xs hg => by
      obtain ⟨L, hL⟩ := hF xs hg
      exact ⟨L, (lamDen_iff _ _ _).1 hL |>.1, fun c => ((lamDen_iff _ _ _).1 hL).2 c⟩) keyS hZ
  funext xs w
  refine propext ⟨fun ⟨b, hb, h⟩ => ?_, fun ⟨b, hb, h⟩ => ?_⟩
  · obtain rfl := hG _ _ hb; exact ⟨xs, hb, (main xs hb w).2 ((key xs w hb).1 h)⟩
  · obtain rfl := hG _ _ hb; exact ⟨xs, hb, (key xs w hb).2 ((main xs hb w).1 h)⟩

/-- The pair test the prelude builds from `R` reads back as `R`: `qtDen (dom(π₂ ∩ π₁R)) = R`. -/
theorem qtDen_estQ (ρ : Val) {V : Obj} (R : Tm V V) :
    qtDen ((Tm.dom (.meet .outr (.comp .outl R))).den ρ) = R.den ρ := by
  funext b c
  refine propext ((qtDen_iff _ b c).trans ?_)
  simp only [Tm.dom_den, Tm.den, Core.Rel.inter_apply, Core.Rel.comp_apply, flip, Function.flip_def, Core.Rel.graph]
  constructor
  · rintro ⟨-, d, ⟨hd, hr⟩, e, he⟩
    obtain ⟨b1, rfl, h⟩ := hr; subst hd; exact h
  · intro h
    exact ⟨trivial, c, ⟨rfl, b, rfl, h⟩, rfl, b, rfl, h⟩

/-- **Greedy fold** as the prelude states it, on the inputs a coreflexive guard `G` admits:
    `G (𝟙÷∋)E(⦇[e, S]⦈ʳ)est(R) = G ⦇[(𝟙÷∋)E(e)est(R), (𝟙÷∋)E(S)est(R)]⦈ʳ`, in the shape the elaborator builds
    (`Λ(X) est(R)`, `Pre.compFuse`). `G` is closed under tail (`hGt`); `R` is a total order on a carrier `U` (`ht`, `htr`,
    `has`) holding every fold value of a guarded input (`hU`); `S(x, ·)` is monotone on `R` between fold values of `xs`
    when `x :: xs` is guarded (`hmono`); `Λ(S)`, `Λ(⦇[e, S]⦈ʳ)`, `Λ(e)` are arrays at every point (`hS`, `hF`, `he`). -/
theorem Tm.greedyFold_den {E V : Obj} {e : Tm .one V} {S : Tm (.prod E V) V} {R : Tm V V} {G : Tm (.arr E) (.arr E)}
    (ρ : Val) (U : V.El → Prop) (hG : ∀ a b, G.den ρ a b → a = b)
    (hGt : ∀ x xs, G.den ρ (x :: xs) (x :: xs) → G.den ρ xs xs)
    (ht : ∀ b c, U b → U c → R.den ρ b c ∨ R.den ρ c b)
    (htr : ∀ b c d, U b → U c → U d → R.den ρ b c → R.den ρ c d → R.den ρ b d)
    (has : ∀ b c, U b → U c → R.den ρ b c → R.den ρ c b → b = c)
    (hU : ∀ xs, G.den ρ xs xs → ∀ u, (Tm.foldr (.ran e) S).den ρ xs u → U u)
    (hmono : ∀ x xs, G.den ρ (x :: xs) (x :: xs) → ∀ u u' c, Extr (R.den ρ) ((Tm.foldr (.ran e) S).den ρ xs) u →
      (Tm.foldr (.ran e) S).den ρ xs u' → R.den ρ u u' → S.den ρ (x, u') c → ∃ c', S.den ρ (x, u) c' ∧ R.den ρ c' c)
    (hS : (Tm.dom (.lam S)).den ρ = (Tm.id (A := .prod E V)).den ρ)
    (hF : (Tm.dom (.lam (.foldr (.ran e) S))).den ρ = (Tm.id (A := .arr E)).den ρ)
    (he : (Tm.dom (.lam e)).den ρ = (Tm.id (A := .one)).den ρ) :
    (Tm.comp G (.comp (.lam (.foldr (.ran e) S)) (.est (.dom (.meet .outr (.comp .outl R)))))).den ρ =
      (Tm.comp G (.foldr (.ran (.comp (.lam e) (.est (.dom (.meet .outr (.comp .outl R)))))) (.comp (.lam S)
        (.est (.dom (.meet .outr (.comp .outl R))))))).den ρ := by
  have hq := qtDen_estQ ρ R
  simp only [Tm.den, Tm.est_den, Tm.ran_den] at hU hmono ⊢
  generalize (Tm.dom (.meet .outr (.comp .outl R))).den ρ = TQ at hq ⊢
  rw [← hq] at ht htr has hmono
  have heA := Tm.entire_of_dom he
  have hE : ∀ x w, (lamDen (e.den ρ) ≫ estDen TQ) x w ↔ Extr (qtDen TQ) (e.den ρ x) w := fun x w =>
    ⟨fun ⟨ys, h1, h2⟩ => (estDen_lam TQ h1 w).1 h2, fun h =>
      let ⟨ys, hy⟩ := heA x; ⟨ys, hy, (estDen_lam TQ hy w).2 h⟩⟩
  have hF' := Tm.entire_of_dom hF
  simp only [Tm.den, Tm.ran_den] at hF'
  have hZe : ∀ b : Obj.one.El, (fun v => ∃ a, a = v ∧ ∃ b', den ρ e b' a ∧ den ρ e b' v) = den ρ e b := fun b =>
    funext fun v => propext ⟨fun ⟨_, rfl, b', h, _⟩ => (show b' = b from rfl) ▸ h,
      fun h => ⟨v, rfl, b, h, h⟩⟩
  refine Rel.Lang.greedyFold_den _ _ _ TQ U _ hG hGt ht htr has hU hmono (Tm.entire_of_dom hS) (fun xs _ => hF' xs)
    fun w => ?_
  generalize (lamDen (e.den ρ) ≫ estDen TQ) = M at hE ⊢
  simp only [Core.Rel.inter_apply, Core.Rel.comp_apply, flip, Function.flip_def, hE]
  constructor
  · rintro ⟨a, rfl, b, hb, -⟩
    rwa [hZe b]
  · intro h
    rw [hZe ()] at h
    exact ⟨w, rfl, (), h, h⟩

end Rel.Lang

/-! ### The greedy fold in program words -/

namespace Rel.Prog
open Rel.Prelude Rel.Lang

/-- **Greedy fold** for the left fold in program words (B&dM's greedy theorem on snoc lists; `foldDen_extr` at the
    prelude's `Λ`, `est`, `⦇⦈`): `G Λ(⦇e, S⦈) est(Q) = G ⦇Λ(e) est(Q), Λ(S) est(Q)⦈`. `G` is a coreflexive closed under
    dropping the last element (`hGi`); `Q` is a strict total order on a carrier `U` (`ht`, `htr`, `has`) holding the
    fold values of guarded inputs (`hU`); the steps from the `Q`-least fold value of `xs` dominate those from every
    other when `xs ++ [x]` is guarded (`hmono`); `Λ(e)`, `Λ(S)` and `Λ(⦇e, S⦈)` on guarded inputs are arrays. -/
@[rel law] theorem greedyFoldL {A B : Obj} (e : Obj.one ⟶ B) (S : B × A ⟶ B) (Q : B ⟶ B) (G : A.L ⟶ A.L)
    (U : B.El → Prop) (hG : G ≤ 𝟙) (hGi : ∀ xs x, G (xs ++ [x]) (xs ++ [x]) → G xs xs)
    (ht : ∀ b c, U b → U c → Q b c ∨ Q c b ∨ b = c)
    (htr : ∀ b c d, U b → U c → U d → Q b c → Q c d → Q b d) (has : ∀ b c, U b → U c → Q b c → Q c b → b = c)
    (hU : ∀ xs, G xs xs → ∀ u, ⦇e, S⦈ xs u → U u)
    (hmono : ∀ xs x, G (xs ++ [x]) (xs ++ [x]) → ∀ u u' c, (Λ ⦇e, S⦈ ≫ est Q) xs u → ⦇e, S⦈ xs u' → Q u u' →
      S (u', x) c → ∃ c', S (u, x) c' ∧ (Q ⊔ 𝟙) c' c)
    (he : ∃ ys, lamDen e () ys) (hS : ∀ p, ∃ ys, lamDen S p ys) (hF : ∀ xs, G xs xs → ∃ ys, lamDen ⦇e, S⦈ xs ys) :
    G ≫ Λ ⦇e, S⦈ ≫ est Q = G ≫ ⦇Λ e ≫ est Q, Λ S ≫ est Q⦈ := by
  have hsup : ∀ b c, (Q ⊔ 𝟙 : B ⟶ B) b c ↔ Q b c ∨ b = c := fun _ _ => Iff.rfl
  have ext : ∀ {X : Obj} (T : X ⟶ B) (a : X.El) (w : B.El), (∃ ys, lamDen T a ys) →
      ((Λ T ≫ est Q) a w ↔ Extr (Q ⊔ 𝟙) (T a) w) := fun T a w h => by
    rw [lamEst_iff_of T Q h]
    refine and_congr_right fun _ => Iff.intro (fun h c hc _ => h c hc) (fun h c hc => ?_)
    by_cases e : c = w
    · exact (hsup _ _).2 (.inr e.symm)
    · exact h c hc e
  have hran : ∀ {Y : Obj} (X : Y ⟶ B) w, (∃ a, ran X a w) ↔ ∃ x, X x w := fun X w => by
    simp only [ran, Pi.inf_apply, inf_Prop_eq, Relation.Comp, flip]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    · obtain ⟨-, -, y, -, hy⟩ := h; exact Exists.intro y hy
    · obtain ⟨y, hy⟩ := h; exact Exists.intro w (And.intro rfl (Exists.intro y (And.intro hy hy)))
  have main := foldDen_extr (R := Q ⊔ 𝟙) (ran e) (ran (Λ e ≫ est Q)) S (Λ S ≫ est Q) U (fun xs => G xs xs) hGi
    (fun b c hb hc => (ht b c hb hc).elim (fun h => .inl ((hsup _ _).2 (.inl h)))
      fun h => h.elim (fun h => .inr ((hsup _ _).2 (.inl h))) fun h => .inl ((hsup _ _).2 (.inr h)))
    (fun b c d hb hc hd h1 h2 => by
      rcases (hsup _ _).1 h1 with h1 | rfl
      · rcases (hsup _ _).1 h2 with h2 | rfl
        · exact (hsup _ _).2 (.inl (htr b c d hb hc hd h1 h2))
        · exact (hsup _ _).2 (.inl h1)
      · exact h2)
    (fun b c hb hc h1 h2 => by
      rcases (hsup _ _).1 h1 with h1 | e
      · rcases (hsup _ _).1 h2 with h2 | e
        · exact has b c hb hc h1 h2
        · exact e.symm
      · exact e)
    hU
    (fun xs x hg u u' c hu hu' huu hc => by
      rcases (hsup _ _).1 huu with h | rfl
      · exact hmono xs x hg u u' c ((ext _ xs u (hF xs (hGi xs x hg))).2 hu) hu' h hc
      · exact Exists.intro c (And.intro hc ((hsup _ _).2 (.inr rfl))))
    (fun xs hg => by
      obtain ⟨L, hL⟩ := hF xs hg
      exact Exists.intro L (And.intro ((lamDen_iff _ _ _).1 hL).1 fun c => ((lamDen_iff _ _ _).1 hL).2 c))
    (fun p c => ext S p c (hS p))
    (fun w => by
      have h2 : (fun v => ∃ a, ran e a v) = e () := by
        funext v; apply propext; rw [hran]
        exact Iff.intro (fun h => by obtain ⟨y, hy⟩ := h; cases y; exact hy) (fun h => Exists.intro () h)
      rw [hran, h2, ← ext e () w he]
      exact Iff.intro (fun h => by obtain ⟨y, hy⟩ := h; cases y; exact hy) (fun h => Exists.intro () h))
  funext xs w
  refine propext (Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨b, hb, h⟩ := h
    obtain rfl := hG _ _ hb
    exact Exists.intro xs (And.intro hb ((main xs hb w).2 ((ext _ xs w (hF xs hb)).1 h)))
  · obtain ⟨b, hb, h⟩ := h
    obtain rfl := hG _ _ hb
    exact Exists.intro xs (And.intro hb ((ext _ xs w (hF xs hb)).2 ((main xs hb w).1 h)))

/-- **Fold congruence under an invariant** (B&dM's refinement of a fold's step): `G ⦇e, S⦈ = G ⦇e, S'⦈` when every
    state `u` of `⦇e, S⦈` met with its next element `x` of a guarded input lies in the coreflexive `J`, and
    `J S = J S'`. `G` is a coreflexive closed under dropping the last element. -/
@[rel law] theorem foldLCongr {A B : Obj} (e : Obj.one ⟶ B) (S S' : B × A ⟶ B) (G : A.L ⟶ A.L) (J : B × A ⟶ B × A)
    (hG : G ≤ 𝟙) (hGi : ∀ xs x, G (xs ++ [x]) (xs ++ [x]) → G xs xs) (hJle : J ≤ 𝟙)
    (hJ : ∀ xs x, G (xs ++ [x]) (xs ++ [x]) → ∀ u, ⦇e, S⦈ xs u → J (u, x) (u, x)) (hJS : J ≫ S = J ≫ S') :
    G ≫ ⦇e, S⦈ = G ≫ ⦇e, S'⦈ := by
  have hS : ∀ p, J p p → ∀ c, S p c ↔ S' p c := fun p hp c => by
    have h := congrFun (congrFun hJS p) c
    simp only [Relation.Comp, eq_iff_iff] at h
    refine Iff.intro (fun hs => ?_) (fun hs => ?_)
    · obtain ⟨b, hb, h'⟩ := h.1 (Exists.intro p (And.intro hp hs))
      exact (hJle p b hb : p = b) ▸ h'
    · obtain ⟨b, hb, h'⟩ := h.2 (Exists.intro p (And.intro hp hs))
      exact (hJle p b hb : p = b) ▸ h'
  have key : ∀ xs, G xs xs → ∀ w, (⦇e, S⦈ : A.L ⟶ B) xs w ↔ (⦇e, S'⦈ : A.L ⟶ B) xs w := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => intro _ w; simp only [foldL]; rw [Rel.Lang.foldDen_empty, Rel.Lang.foldDen_empty]
    | append_singleton xs x ih =>
      intro hg w
      simp only [foldL] at ih ⊢
      rw [Rel.Lang.foldDen_snoc, Rel.Lang.foldDen_snoc]
      refine exists_congr fun u => Iff.intro (fun h => ?_) (fun h => ?_)
      · obtain ⟨hu, hs⟩ := h
        exact And.intro ((ih (hGi _ _ hg) u).1 hu) ((hS _ (hJ xs x hg u hu) w).1 hs)
      · obtain ⟨hu, hs⟩ := h
        have hu' := (ih (hGi _ _ hg) u).2 hu
        exact And.intro hu' ((hS _ (hJ xs x hg u hu') w).2 hs)
  funext xs w
  refine propext (Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨b, hb, h⟩ := h
    obtain rfl := hG _ _ hb
    exact Exists.intro xs (And.intro hb ((key xs hb w).1 h))
  · obtain ⟨b, hb, h⟩ := h
    obtain rfl := hG _ _ hb
    exact Exists.intro xs (And.intro hb ((key xs hb w).2 h))

end Rel.Prog
